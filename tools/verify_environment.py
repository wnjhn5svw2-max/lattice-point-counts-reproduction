#!/usr/bin/env python3
"""Verify the exact public dependency pins and generate a local Lake override."""
import argparse,hashlib,json,os,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def load(p):return json.loads(p.read_text(encoding='utf-8'))
def demand(c,what):
    if not c:raise RuntimeError(what)
def list_hashes(path):
    return {p:h for h,p in (line.split('  ') for line in path.read_text().splitlines())}
def tree(path):
    values={}; notices=[]
    for d,dirs,files in os.walk(path):
        dirs[:]=[n for n in dirs if n not in ('.git','.lake')]
        for f in files:
            p=Path(d)/f; rel=p.relative_to(path).as_posix()
            if f.endswith('.lean') or f in ('lean-toolchain','lake-manifest.json','lakefile.toml'):
                values[rel]=sha(p)
            if re.fullmatch(r'(?i)notice(?:[. _-].*)?',f):notices.append(rel)
    canonical=json.dumps(values,sort_keys=True,separators=(',',':')).encode()
    return len(values),hashlib.sha256(canonical).hexdigest(),sorted(notices)
def verify(env,override=None):
    lock=load(ROOT/'lean/sources.lock.json'); mf=load(ROOT/'lean/lake-manifest.json')
    packages=mf['packages']; other=load(env/'mathlib/lake-manifest.json')['packages']
    demand(len(lock)==len(packages)==9,'9 packages')
    demand({p['name']:p['rev'] for p in packages}=={n:d['commit'] for n,d in lock.items()},'project lock/rev')
    demand({p['name']:p['rev'] for p in other}=={n:d['commit'] for n,d in lock.items() if n!='mathlib'},'mathlib lock/rev')
    lic={r['pkg']:r for r in load(ROOT/'pins/dependency_licenses.json')}
    for hpath,hashv in list_hashes(ROOT/'pins/official_sources.sha256').items():
        p=env/'fresh'/Path(hpath).name;demand(sha(p)==hashv,('archive hash',p.name))
    caches=list_hashes(ROOT/'pins/cache.sha256')
    demand(len(caches)==2256,'2256 cache count')
    demand(all(sha(env/p)==h for p,h in caches.items()),'cache archive SHA')
    overrides=[]
    for pkg in packages:
        n=pkg['name'];meta=lock[n];path=env/'mathlib' if n=='mathlib' else env/'mathlib/.lake/packages'/n
        count,digest,notices=tree(path)
        demand(count==meta['source_count'] and digest==meta['source_tree_sha256'],('source tree',n))
        archive=env/'fresh'/('math.tar.gz' if n=='mathlib' else n+'.tgz')
        demand(sha(archive)==meta['archive_sha256'],('tarball SHA',n))
        license_data=(path/'LICENSE').read_bytes()
        blob=hashlib.sha1(f'blob {len(license_data)}\0'.encode()+license_data).hexdigest()
        demand(pkg['url']==meta['url'] and blob==lic[n]['git_blob_sha'] and lic[n]['ref']==meta['commit'],('pin/license',n))
        print(json.dumps(dict(package=n,commit=meta['commit'],files=count,source_tree_sha256=digest,license=lic[n]['license'],license_blob=blob,notice_filenames=notices),sort_keys=True))
        overrides.append({**{k:pkg[k] for k in ('name','scope','inherited','configFile','manifestFile')},'type':'path','dir':str(path.resolve())})
    if override:
        override.write_text(json.dumps(dict(version=mf['version'],packages=overrides),indent=2)+'\n')
    print('PASS: pinned dependency archives, source trees, LICENSE blobs, cached archives; not full upper dependency source build')
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('env',type=Path);a.add_argument('--override',type=Path)
    args=a.parse_args();verify(args.env.resolve(),args.override)
