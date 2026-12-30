"""Recompute rows L512-518 directly from R3 L488-494. No signed law input."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
from math import ceil,comb
import json
def calc(h,odd):
    def prob(q):
        t=min(Q(1,4),h/q) if q else Q(1,4)
        return 4*(h*t-q*t*t/2)
    coeff=Counter(tuple(sorted((a,b,c+1))) for a,b,c in product(range(2),repeat=3) if (a+b+c)%2==odd)
    rows=[];mu=[1,3*h,0,0]
    for w,k in sorted(coeff.items()):
        vals=[]
        for j in (2,3):
            v=sum(prob(max(S)-min(S)) for S in combinations(w,j))
            vals.append(v*16);mu[j]+=k*v/4
        assert all(v.denominator==1 for v in vals)
        rows.append([list(w),k,*map(int,vals)])
    A=[sum((-1)**(j-i)*comb(j,i)*mu[j] for j in range(i,4)) for i in range(4)]
    assert all(t>=0 for t in A) and sum(A)==1
    if h==Q(1,4):assert sum(t*(i-3*h)**2 for i,t in enumerate(A))==Q(9,8)
    return rows,A
R={};seq=[]
for h,den,even,odd in [(Q(1,4),64,[38,12,6,8],[39,9,9,7]),(Q(1,2),32,[11,5,5,11],[11,5,5,11])]:
    for i,expect in enumerate((even,odd)):
        rows,A=calc(h,i)
        assert [x*den for x in A]==expect
        R[str(h)+' '+('odd' if i else 'even')]=dict(rows=rows,numerators=expect,denominator=den)
        if den==64:seq.extend(rows)
assert [v[1:] for v in seq]==[[1,8,2],[2,5,1],[1,12,4],[1,6,1],[2,8,2],[1,8,2]]
cases=0
for L in range(1,10):
    for eps in (Q(1,2),Q(1,10**3),Q(1,10**12)):
        for a,b in [(L-eps,1-eps),(Q(L),Q(1)),(L+eps,eps)]:
            n=ceil(a)
            assert a-n+1==b
            for r in range(1,12):
                assert (r>=n)==(a<=r)
                if r<n:assert a>1 and r+1<=n
                cases+=1
R.update(boundary_tests=cases,table=seq)
print(json.dumps(R,indent=2))
