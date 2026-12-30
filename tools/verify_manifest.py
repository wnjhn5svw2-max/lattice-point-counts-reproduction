#!/usr/bin/env python3
"""Check complete repository candidate inventory; no in-tree build output allowed."""
import hashlib
from pathlib import Path
root=Path(__file__).resolve().parents[1]
rows=[l.split('  ',1) for l in (root/'SOURCE_MANIFEST.sha256').read_text().splitlines()]
ref={p:h for h,p in rows}
observed={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in root.rglob('*') if p.is_file() and p.relative_to(root).as_posix()!='SOURCE_MANIFEST.sha256'}
if len(rows)!=len(ref) or ref!=observed:raise SystemExit(f'FAIL inventory missing={sorted(ref.keys()-observed.keys())} extra={sorted(observed.keys()-ref.keys())} mismatched={sorted(k for k in ref.keys()&observed.keys() if ref[k]!=observed[k])}')
print(f'PASS complete inventory {len(ref)} files + self-excluded manifest')
