#!/usr/bin/env python3
"""Candidate-only structural verification. Node encoding/parsers adapted from J5P-R3 audit. Not a new proof checker."""
import argparse, collections as C, csv, datetime as dt, gzip, hashlib, io, json
from pathlib import Path
import platform, re, sys, time, tomllib, zipfile

P='J4D_B06_M_OFFICIAL_v1_0'
ROOT='J4D.fixed_profile_theorem'
AX={'Classical.choice','Quot.sound','propext'}
DANGER=re.compile(r'\b(?:sorry|sorryAx|admit|admitAx|axiom|axioms|unsafe|partial|implemented_by|native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd|macro|elab|set_option|opaque|extern|initialize)\b|#(?:eval|run|compile)|\bdecide\s*\+native')
KIDS={'lam':(2,3),'pi':(2,3),'app':(1,2),'proj':(3,),'let':(2,3,4),'meta':(1,), 'sort':(), 'const':(), 'lit':(), 'b':()}
def test(result, detail):
    if not result:raise ValueError(detail)
def stamp():return dt.datetime.now(dt.timezone(dt.timedelta(hours=9))).isoformat(timespec='seconds')
def sha(b):return hashlib.sha256(b if isinstance(b,bytes) else b.encode('utf-8')).hexdigest()
def canonical(v):return json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n'
def save(p,v):p.write_text(canonical(v),encoding='utf-8')
def csvout(p,rows):
    with p.open('w',encoding='utf-8',newline='') as fp:
        w=csv.DictWriter(fp,list(rows[0]),lineterminator='\n');w.writeheader();w.writerows(rows)
def unique(items):
    d=dict(items);test(len(d)==len(items),'duplicate JSON key');return d
def js(b):return json.loads(b,object_pairs_hook=unique)
def zipped(b):
    z=zipfile.ZipFile(io.BytesIO(b))
    test(len(z.namelist())==len(set(z.namelist())) and not z.testzip(),'ZIP names/CRC')
    return z
def reach(g,seeds):
    seen=set(seeds);pending=list(seen)
    while pending:
        new=g[pending.pop()]-seen
        if new: pending.extend(new);seen.update(new)
    return seen
def entrypaths(d):
    return {p.relative_to(d).as_posix():p.read_bytes() for p in d.rglob('*') if p.is_file()}
def module(p):return p.removesuffix('.lean').replace('/','.')
def parse_source(files):
    entries={}; imports={}; vectors=set(); hazards=[]
    for f,b in sorted(files.items()):
        if not f.endswith('.lean'):continue
        m=module(f);imports[m]=set()
        # This exact corpus has no string literals. Mask nested comments, preserving locations.
        ns='';depth=0;last=None
        for j,line in enumerate(b.decode().splitlines(),1):
            i=0;s=''
            while i<len(line):
                if not depth and line.startswith('--',i):break
                if line.startswith('/-',i):depth+=1;i+=2;s+=' ';continue
                if depth and line.startswith('-/',i):depth-=1;i+=2;continue
                if not depth:s+=line[i]
                i+=1
            if not s.strip():continue
            test('"' not in s,(f,j,'unexpected string'))
            if DANGER.search(s):hazards.append([f,j,s])
            if re.search(r'\b(?:bandEven|bandOdd|bandHalf)\b|(?:38|39)\s*/\s*64\b|11\s*/\s*32\b',s):vectors.add(f)
            if s[0].isspace():
                test(last is not None,(f,j,'unexpected indent'))
                entries[last]['end']=j;continue
            last=None
            if s.startswith('import '):
                test(re.fullmatch(r'import [\w.]+',s.strip()),(f,j,s))
                imports[m].add(s.split()[1]);continue
            if s.startswith('namespace '):ns=s.split()[1];continue
            if s.startswith('end '):test(ns==s.split()[1],(f,j,s));ns='';continue
            if s.startswith(('open ','noncomputable section','variable ')):continue
            h=re.match(r'^(?:@\[simp\]\s+)?(theorem|def|instance|structure|abbrev)\s+(\w+)(?=\s|$)',s)
            test(ns and h,(f,j,s))
            last=ns+'.'+h[2]
            test(last not in entries,('duplicate',last))
            entries[last]=dict(path=f,kind=h[1],start=j,end=j)
        test(not depth and not ns,('unclosed',f))
    test(not hazards,('suspicious tokens',hazards))
    users=set(imports)
    test(len(users)==69,'module count')
    external=set().union(*imports.values())-users
    test(all(s.startswith('Mathlib.') for s in external),external)
    internal={m:v&users for m,v in imports.items()}
    test(reach(internal,['B06'])==users,'incomplete B06 import graph')
    for m,refs in internal.items():test(m not in reach(internal,refs),('cycle',m))
    rows=[dict(module=m,source_sha256=sha(files[m.replace('.','/')+'.lean']),user_imports=' '.join(sorted(internal[m])),external_imports=' '.join(sorted(imports[m]-users)),reachable_from_B06=True) for m in sorted(users)]
    metrics=dict(modules=len(users),B06=len(reach(internal,['B06'])),default_J4A=len(reach(internal,['J4A'])),direct_external_modules=len(external),danger_token_hits=hazards,vector_token_files=sorted(vectors))
    return entries,rows,metrics
def compare_locks(files,out=None):
    conf=tomllib.loads(files['completed.toml'].decode())
    lake=js(files['lake-manifest.json']);pins=js(files['sources.lock.json'])
    test(files['lean-toolchain'].strip()==b'leanprover/lean4:v4.19.0','toolchain pin')
    test(conf['defaultTargets']==['J4A'] and [x['name'] for x in conf['lean_lib']]==['J4A','J4B','J4C','J4D','B06'],'Lake targets')
    test(conf['require']==[dict(name='mathlib',git=pins['mathlib']['url'],rev=pins['mathlib']['commit'])],'direct mathlib')
    test(len(lake['packages'])==len(pins)==9 and {x['name'] for x in lake['packages']}==set(pins),'dependency names')
    rows=[]
    for pkg in lake['packages']:
        k=pkg['name'];p=pins[k]
        test(pkg['type']=='git' and p['url']==pkg['url'] and p['commit']==pkg['rev'] and re.fullmatch('[a-f0-9]{40}',pkg['rev']),k)
        test(p['source_count']>0 and all(re.fullmatch('[a-f0-9]{64}',p[field]) for field in ('archive_sha256','source_tree_sha256')),k)
        rows.append(dict(name=k,inputRev=pkg['inputRev'],**p,lock_equals_lake_rev_and_url=True))
    if out is not None:csvout(out/'dependency_pins.csv',rows)
    return rows
def digest_nodes(raw):
    # Convert node-local indices to hashes. No term ID is compared across runs.
    term=[];fingerprints=[];local={};edges={};modules=[];rejected={};ax=set();repeated=[]
    for line in gzip.open(io.BytesIO(raw),'rt',encoding='utf-8'):
        tag,body=line.rstrip('\n').split(' ',1)
        if tag=='M': modules.append(body);continue
        v=json.loads(body)
        if tag=='D':
            key=v[:]
            for slot in KIDS[v[0]]:
                j=v[slot]
                test(type(j) is int and 0<=j<len(term),('non-backward pointer',j))
                key[slot]=fingerprints[j]
            fingerprints.append(sha(json.dumps(key,ensure_ascii=False,separators=(',',':'))))
            term.append(v)
        elif tag=='X':
            test(v[3] or v[4],('not excluded',v[:5]))
            rejected[v[1]]=v[:5]
        elif tag=='L':
            mod,n,kind,u,p,typ,val,i,j=v
            test(not u and not p and kind in {'theorem','def','ctor','inductive','rec'},('bad local',n,kind))
            test((j is None)==(kind not in {'theorem','def'}),('body',n))
            def constants(index):
                ids=set();todo=[] if index is None else [index];result=set()
                while todo:
                    q=todo.pop()
                    if q in ids:continue
                    test(0<=q<len(term),('bad term',q))
                    ids.add(q);x=term[q]
                    if x[0]=='const':result.add(x[1])
                    todo.extend(x[r] for r in KIDS[x[0]])
                return result
            test(constants(i)==set(typ) and constants(j)==set(val),('term direct refs',n))
            rec=(mod,kind,sorted(set(typ)),sorted(set(val)),fingerprints[i],fingerprints[j] if j is not None else None)
            if n in local:
                test(local[n][1:]==rec[1:],('inconsistent generated duplicate',n))
                repeated.append(n)
            else:local[n]=rec
        elif tag=='G':
            n,k,u,p,deps=v
            test(not u and not p and n not in edges and n not in {'sorryAx','Lean.trustCompiler'} and not n.startswith(('Lean.ofReduce','IA.')),('graph forbidden',n))
            edges[n]=set(deps)
            if k=='axiom':ax.add(n)
        else:raise ValueError(tag)
    test(len(modules)==len(set(modules))==69 and len(local)==894 and len(rejected)==180,('shape',len(modules),len(local),len(rejected)))
    test(ax==AX and not set(rejected)&set(edges) and set(local)<=set(edges),('graph/axiom',ax))
    test(all(q<=edges.keys() for q in edges.values()),'dangling edge')
    test(reach(edges,local)==set(edges),'uncovered external nodes')
    for n,(mod,kind,t,v,_,_) in local.items():
        test(edges[n]==set(t+v)|({'J4B.Strip.mk'} if kind=='inductive' else set()),('local graph edges',n))
    return modules,local,edges,rejected,repeated,len(term)

def compact(v): return json.dumps(v,ensure_ascii=False,separators=(',',':')).encode()

def compare_source(root, e):
    files=entrypaths(root/'lean')
    entries, modules, metrics=parse_source(files)
    metrics['pinned_packages']=len(compare_locks(files))
    ds=e['declarations']
    test(len(entries)==len(ds)==619 and set(entries)==set(ds),'source declaration roster')
    test(sum(v['additional109'] for v in ds.values())==109,'delta roster')
    for n,x in entries.items():
        a=ds[n]; b=files[x['path']]
        test(x['path']==a['path'] and x['kind']==a['source_kind'] and [x['start'],x['end']]==a['lines'],('source range',n))
        excerpt=b''.join(b.splitlines(True)[x['start']-1:x['end']])
        test((sha(b),sha(excerpt))==(a['file_sha256'],a['declaration_sha256']),('source SHA',n))
    test(metrics['direct_external_modules']==25 and metrics['default_J4A']==14,'import closure')
    return metrics,modules

def compare_live(raw,e,modules):
    mods,local,edges,rejected,dups,count=digest_nodes(raw)
    ds=e['declarations']; additional={n for n,row in ds.items() if row['additional109']}
    test(set(mods)=={r['module'] for r in modules},'module list')
    reverse={n:set() for n in edges}
    for n,refs in edges.items():
        for x in refs:reverse[x].add(n)
    by_ax={a:reach(reverse,[a]) for a in AX}
    main=reach(edges,[ROOT]); delta=reach(edges,additional); axfreq=C.Counter()
    for n,row in ds.items():
        mod,kind,typ,val,h_type,h_value=local[n]
        ax=sorted(a for a in by_ax if n in by_ax[a])
        test((mod,kind,h_type,h_value)==(row['module'],row['kernel_kind'],row['type_sha256'],row['body_sha256']),('kernel structure',n))
        test((len(typ),sha(compact(typ)),len(val),sha(compact(val)))==
            (row['direct_type_count'],row['direct_type_sha256'],row['direct_value_count'],row['direct_value_sha256']),('direct dependency SHA',n))
        test(ax==row['reachable_axioms'],('reachable axioms',n))
        if n in additional:test(set(ax)==AX,('additional declaration axiom set',n))
        axfreq[' '.join(ax) or '(none)']+=1
    ghash=hashlib.sha256()
    for n in sorted(edges):ghash.update(json.dumps([n,sorted(edges[n])],ensure_ascii=False).encode()+b'\n')
    got=dict(terms=count,modules=len(mods),rows_compared=len(ds),valid_body_digests=sum(local[n][5] is not None for n in ds),
        delta_checked=len(additional),safe_local=len(local),generated_safe=len(local)-len(ds),generated_duplicates=sorted(dups),
        excluded_compiler=len(rejected),excluded_in_closure=len(rejected.keys()&edges.keys()),graph_vertices=len(edges),
        graph_edges=sum(map(len,edges.values())),reachable_from_delta=len(delta),main_reach=len(main),main_user_written=len(main&ds.keys()),
        main_delta=len(main&additional),axioms=sorted(AX),axiom_frequency=dict(axfreq),local_structure=sha(canonical(local)),
        edge_digest=ghash.hexdigest(),excluded_digest=sha(canonical(rejected)))
    test(got==e['replay_metrics'],('baseline structural metrics mismatch',{k:(v,e['replay_metrics'].get(k)) for k,v in got.items() if e['replay_metrics'].get(k)!=v}))
    return got

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dag',type=Path,help='new same-kernel ReplayLive output, raw text or gzip')
    args=ap.parse_args()
    root=Path(__file__).resolve().parents[1]
    expected=js((root/'verification/expected_formal.json').read_bytes())
    metrics,modules=compare_source(root,expected)
    print(json.dumps({'status':'PASS_SOURCE_ONLY','source_metrics':metrics,'declarations':619,'delta':109},ensure_ascii=False,sort_keys=True))
    if args.dag:
        raw=args.dag.read_bytes()
        if not raw.startswith(b'\x1f\x8b'):raw=gzip.compress(raw,mtime=0)
        got=compare_live(raw,expected,modules)
        print(json.dumps({'status':'PASS_STRUCTURE_OF_SUPPLIED_DAG','metrics':got},sort_keys=True))
    else:print('Lean execution and live DAG comparison: NOT_RUN by this invocation')
if __name__=='__main__':main()
