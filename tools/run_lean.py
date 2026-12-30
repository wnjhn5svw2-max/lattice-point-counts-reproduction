#!/usr/bin/env python3
"""Candidate-only B06 clean project build, same-kernel replay, and controls."""
import argparse,gzip,hashlib,json,os,re,shutil,subprocess as sp,sys,platform
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def files(p):
    return {x.relative_to(p).as_posix():hashlib.sha256(x.read_bytes()).hexdigest() for x in p.rglob('*') if x.is_file() and not {'.lake','.git'}&set(x.relative_to(p).parts)}
def demand(c,msg):
    if not c:raise RuntimeError(msg)
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('env',type=Path);a.add_argument('out',type=Path)
    args=a.parse_args();env=args.env.resolve();out=args.out.resolve()
    demand(ROOT not in out.parents and ROOT!=out,'output must be outside release tree')
    out.mkdir(parents=True,exist_ok=False)
    proj=out/'project';shutil.copytree(ROOT/'lean',proj)
    start=files(proj);demand(len(start)==73 and not list(proj.rglob('*.olean')) and not (proj/'.lake').exists(),'clean source tree')
    logs=out/'logs';logs.mkdir()
    overrides=out/'packages.local.json'
    variables={k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_GITHASH','LAKE_HOME','PYTHONOPTIMIZE')}
    demand(all(os.access(env/'lean/bin'/bin_name,os.X_OK) for bin_name in ('lean','lake')),'missing toolchain executable')
    variables.update(PATH=str(env/'lean/bin')+':'+os.environ['PATH'],LEAN_NUM_THREADS='3')
    def run(label,argv,rc=0):
        from datetime import datetime, timezone, timedelta
        now=lambda:datetime.now(timezone(timedelta(hours=9))).isoformat(timespec='seconds')
        t=now();r=sp.run([str(v) for v in argv],cwd=proj,env=variables,capture_output=True)
        (logs/(label+'.stdout')).write_bytes(r.stdout);(logs/(label+'.stderr')).write_bytes(r.stderr)
        record=dict(label=label,argv=[str(v) for v in argv],started_jst=t,finished_jst=now(),return_code=r.returncode,expected_rc=rc,out_sha256=hashlib.sha256(r.stdout).hexdigest(),err_sha256=hashlib.sha256(r.stderr).hexdigest())
        (logs/(label+'.json')).write_text(json.dumps(record,indent=2)+'\n')
        print(json.dumps(record),flush=True)
        demand(r.returncode==rc,('exit code',label));return r.stdout.decode(),r.stderr.decode()
    python=[sys.executable,'-I','-B']
    run('manifest_pre',python+[ROOT/'tools/verify_manifest.py'])
    run('formal_pre',python+[ROOT/'tools/verify_formal.py'])
    v=run('pins_pre',python+[ROOT/'tools/verify_environment.py',env,'--override',overrides])
    version,_=run('lean_version',['lean','--version'])
    lakever,_=run('lake_version',['lake','--version'])
    demand('4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94' in version and '5.0.0-6caaee8' in lakever,'toolchain version')
    lake=['lake','--packages='+str(overrides),'--file=completed.toml']
    b,err=run('B06',lake+['--wfail','build','B06'])
    demand(not re.search(r'(?i)(?:warning|error):',b+err) and 'Build completed successfully.' in b,'build failure/warnings')
    expected={p[:-5].replace('/','.') for p in start if p.endswith('.lean')}
    products={p.relative_to(proj/'.lake/build/lib/lean').as_posix()[:-6].replace('/','.') for p in (proj/'.lake/build/lib/lean').rglob('*.olean')}
    built=re.findall(r'\bBuilt ([.\w]+)',b)
    demand(len(expected)==len(built)==69 and expected==set(built)==products,'69 modules')
    demand(files(proj)==start==files(ROOT/'lean'),'immutable source')
    run('pins_post',python+[ROOT/'tools/verify_environment.py',env])
    # Build a deterministic topological order from the fixed import closure.
    internal={};external=set();order=[]
    for_rel=[k for k in start if k.endswith('.lean')]
    for f in for_rel:
        internal[f[:-5].replace('/','.')]=re.findall(r'^import +(\S+)',(proj/f).read_text(),re.M)
    def visit(n):
        if n in order:return
        if n not in internal:external.add(n);return
        for d in internal[n]:visit(d)
        order.append(n)
    visit('B06')
    demand(len(order)==69==len(internal) and len(external)==25 and all(n.startswith('Mathlib.') for n in external),'import closure')
    mod=out/'modules.txt';ext=out/'external.txt'
    mod.write_text('\n'.join(order)+'\n');ext.write_text('\n'.join(sorted(external))+'\n')
    def lean(label,args,rc=0):
        text,err=run(label,lake+['env','lean','-j1','-DwarningAsError=true']+args,rc)
        demand(not err and 'warning:' not in text,('Lean warning/stderr',label))
        return text
    for label,neg in [('Probe',[]),('Smoke',[]),('Meaning',[]),('Reject',[4,6,8,12]),('Refute',[5,9,11,11,14])]:
        stdout=lean(label,[ROOT/'verification'/f'{label}.lean'],int(bool(neg)))
        fail=[int(x) for x in re.findall(r':(\d+):\d+: error: (?:application )?type mismatch',stdout)]
        demand(fail==neg and stdout.count('error:')==len(neg),('control error line',label))
        if label=='Probe':demand("depends on axioms" in stdout,'probe axioms')
        elif label=='Meaning':demand(stdout.count('depends on axioms:')==8,'8 meaning probes')
        elif label=='Smoke':demand(not stdout,'Smoke output')
    dag=out/'dag.txt'
    s=lean('ReplayLive',['--run',ROOT/'verification/ReplayLive.lean',mod,ext,dag])
    demand('PASS same-kernel replay;' in s,'replay output')
    dg=out/'dag.txt.gz';dg.write_bytes(gzip.compress(dag.read_bytes(),compresslevel=5,mtime=0))
    run('verify_formal',python+[ROOT/'tools/verify_formal.py','--dag',dg])
    run('finite',python+[ROOT/'verify_checks.py'])
    demand(files(proj)==start==files(ROOT/'lean'),'immutable source after replay')
    run('manifest_post',python+[ROOT/'tools/verify_manifest.py'])
    print('PASS candidate project clean build: 69 modules; same-kernel replay and 619/109 structure; prebuilt upstream dependency cache; 12 finite checks')
if __name__=='__main__':main()
