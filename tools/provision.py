#!/usr/bin/env python3
"""Download verified public toolchain/deps/prebuilt cache to a NEW environment. Linux x86_64 only."""
import argparse,concurrent.futures as cf,subprocess as sp,hashlib,json,re,sys,platform
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def demand(c,msg):
    if not c:raise RuntimeError(msg)
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('env',type=Path);a.add_argument('--timeout',type=int,default=210);a.add_argument('--workers',type=int,default=16)
    args=a.parse_args();env=args.env.resolve();demand(platform.system()=='Linux' and platform.machine()=='x86_64','Linux x86_64 archive profile')
    env.mkdir(parents=True,exist_ok=False)
    (env/'fresh').mkdir();(env/'cache').mkdir()
    archive={p.removeprefix('env/'):h for h,p in (l.split('  ') for l in (ROOT/'pins/official_sources.sha256').read_text().splitlines())}
    retrieval=json.loads((ROOT/'pins/retrieval.json').read_text())
    jobs=[]
    for m in retrieval:
        f,h,url=m['file'],m['sha256'],m['url']
        demand(h==archive[f] and re.fullmatch(r'[a-zA-Z0-9.]+',f) and re.fullmatch(r'https://(github.com|codeload.github.com|releases.lean-lang.org)/[a-zA-Z0-9./_+-]+',url),('unexpected archive input',f))
        jobs.append(('fresh/'+f,h,url))
    demand(len(jobs)==len(archive)==12,'archive count')
    caches=[]
    for line in (ROOT/'pins/cache.sha256').read_text().splitlines():
        h,f=line.split('  ');demand(re.fullmatch(r'cache/[a-f0-9]{16}\.ltar',f),'unexpected cache name')
        caches.append((f,h,'https://lakecache.blob.core.windows.net/mathlib4/f/'+Path(f).name))
    demand(len(caches)==2256 and len(set(j[0] for j in jobs+caches))==2268,'cache count/duplicates')
    def fetch(job):
        filename,h,url=job;p=env/filename;tmp=Path(str(p)+'.tmp')
        result=sp.run(['curl','-q','-fsSL','--max-time',str(args.timeout),url,'-o',str(tmp)],capture_output=True)
        got=sha(tmp) if tmp.is_file() else None
        success=result.returncode==0 and got==h
        print(json.dumps(dict(file=filename,rc=result.returncode,sha256=got,expected=h,match=success)),flush=True)
        demand(success,('public fetch/hash failed',filename))
        tmp.replace(p)
    # Run one toolchain transfer first; explicit failure stops without attempting thousands of caches.
    first=next(j for j in jobs if j[0]=='fresh/lean.tar.zst')
    fetch(first)
    with cf.ThreadPoolExecutor(max_workers=args.workers) as ex:
        list(ex.map(fetch,[j for j in jobs if j!=first]))
        list(ex.map(fetch,caches))
    math=env/'mathlib';lean=env/'lean';tools=env/'tools'
    for p in (math,lean,tools):p.mkdir()
    def xt(f,d):sp.run(['tar','-xf',str(env/'fresh'/f),'--strip-components=1','-C',str(d)],check=True)
    xt('math.tar.gz',math);xt('lean.tar.zst',lean);xt('leantar.tar.gz',tools)
    for f in sorted((env/'fresh').glob('*.tgz')):
        d=math/'.lake/packages'/f.stem;d.mkdir(parents=True);xt(f.name,d)
    d=math/'.lake/packages/proofwidgets/.lake/build';d.mkdir(parents=True)
    sp.run(['tar','-xf',str(env/'fresh/widgets.tar.gz'),'-C',str(d)],check=True)
    sp.run([str(tools/'leantar'),'-x',*[str(env/j[0]) for j in caches]],cwd=math,check=True,stdout=sys.stderr)
    sp.run([sys.executable,'-I','-B',str(ROOT/'tools/verify_environment.py'),str(env)],check=True)
    print('PASS PROVISION WITH PINNED PREBUILT CACHE — not source rebuild',flush=True)
if __name__=='__main__':main()
