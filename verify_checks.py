"""Finite diagnostics only; no network, no publication."""
from pathlib import Path
import hashlib
import subprocess
import sys
import json
ROOT = Path(__file__).resolve().parent
CHECKS = {"b05": ("complement","group","half","mixture","phase","separation"),
          "b06": ("base","cells","end","three","check_b06","check_extra")}
def sha(b):
    return hashlib.sha256(b).hexdigest()
def main():
    ok = True
    for group, names in CHECKS.items():
        for name in names:
            p = ROOT / "checks" / group / (name+".py")
            expected = (ROOT / "data" / group / (name+".json")).read_bytes()
            try:
                r = subprocess.run([sys.executable,"-I","-B",str(p)], cwd=ROOT,
                                   capture_output=True, timeout=120)
                match = r.returncode == 0 and r.stdout == expected and json.loads(r.stdout) == json.loads(expected)
                print(group, name, "PASS" if match else "FAIL", sha(r.stdout), flush=True)
                ok = ok and match
            except (subprocess.TimeoutExpired, ValueError) as exc:
                print(group, name, "FAIL", type(exc).__name__)
                ok = False
    return 0 if ok else 1
if __name__ == "__main__":
    raise SystemExit(main())
