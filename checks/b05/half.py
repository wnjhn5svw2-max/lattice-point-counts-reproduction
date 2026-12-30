"""Two explicit profiles on width two. Integrate the two-dimensional
phase square using the exact affine partition for this example only.
At h=1/4 or 1/2 the lines y=0,1, f(u+i)+h-k, f(u+i)-k
can cross in 0<u<1 only at u=1/2; shift by an integer preserves them.
Vertical fibre lengths are affine on each resulting open subinterval;
midpoint quadrature is therefore exact. No mixture identity used."""
from fractions import Fraction as Q
from collections import Counter
import json
def law(f,h):
    C=Counter()
    for u in (Q(1,4),Q(3,4)):
        b=[f(u),f(u+1)]
        lines={Q(0),Q(1)}|{v-v.__floor__() for a in b for v in [a,a+h]}
        for x,y in zip(sorted(lines),sorted(lines)[1:]):
            v=(x+y)/2
            N=sum(a<v+k<a+h for a in b for k in range(-2,9))
            C[N]+=(y-x)/2
    assert sum(C.values())==1
    return C
p=lambda x:x/4
q=lambda x:max(Q(0),(x-1)/2)
out={}
for l in range(7):
    h=l+Q(1,2)
    B=law(p,h);D=law(q,h)
    assert B==D=={2*l:Q(1,4),2*l+1:Q(1,2),2*l+2:Q(1,4)}
    t=l+Q(1,4)
    R=law(p,t);S=law(q,t)
    assert R=={2*l:Q(1,2),2*l+1:Q(1,2)}
    assert S=={2*l:Q(9,16),2*l+1:Q(3,8),2*l+2:Q(1,16)}
    out[str(h)]=[B,D];out[str(t)]=[R,S]
print(json.dumps(dict(status='PASS',laws=28,pairs=out),indent=2,default=str,sort_keys=True))
