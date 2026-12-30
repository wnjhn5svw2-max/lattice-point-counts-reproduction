"""Exact finite regression; independent lattice row enumeration, not a proof.
All endpoints and area calculations are rational. Only R3 fixed bands, B06.
"""
from fractions import Fraction as F
from itertools import product,combinations
from math import ceil,comb
import json
def profiles(a,p,e):
    n=ceil(a); b=a-n+1
    words=[w for w in product([0,1],repeat=p) if sum(w)%2==e]
    d=b/len(words)
    segments=[]
    for s,w in enumerate(words):
        m=[F(v+(i==p-1)) for i,v in enumerate(w)]+[F(0)]*(n-p)
        l=s*d; r=l+d; mid=(l+r)/2
        segments.append((l,mid,[(v/(2*d),-v*l/(2*d)) for v in m]))
        segments.append((mid,r,[(-v/(2*d),v*r/(2*d)) for v in m]))
    if b<1:segments.append((b,F(1),[(F(0),F(0))]*(n-1)))
    return segments
def val(line,x):return line[0]*x+line[1]
def distribution(a,p,h,e):
    n=ceil(a); out=[F(0)]*(n+1); cells=0
    for l,r,lo in profiles(a,p,e):
        lines={(F(0),F(0)),(F(0),F(1))}
        for m,c in lo:
            for k in range(-1,3):
                lines.add((m,c-k));lines.add((m,c+h-k))
        cuts={l,r}
        for x,y in combinations(lines,2):
            if x[0]!=y[0]:
                z=(y[1]-x[1])/(x[0]-y[0])
                if l<z<r:cuts.add(z)
        cuts=sorted(cuts)
        for L,R in zip(cuts,cuts[1:]):
            u=(L+R)/2
            vs=sorted({ln for ln in lines if 0<=val(ln,u)<=1},key=lambda x:val(x,u))
            for v0,v1 in zip(vs,vs[1:]):
                v=(val(v0,u)+val(v1,u))/2
                if val(v0,u)==val(v1,u):continue
                # Explicit shared-phase lattice count, retaining open endpoints
                count=0
                for i,line in enumerate(lo):
                    assert 0<u+i<a
                    x=val(line,u)
                    for k in range(-1,3):
                        count+=int(x<v+k<x+h)
                mass=(R-L)*(val(v1,L)-val(v0,L)+val(v1,R)-val(v0,R))/2
                assert mass>=0
                out[count]+=mass;cells+=1
    assert sum(out)==1
    return out,cells
def main():
    widths=list(map(F,['11/10','3/2','2','7/3','3','13/4','4','19/5','5','11/2','6']))
    heights=list(map(F,['1/16','1/8','1/4','3/8','1/2','5/8','7/8','15/16']))
    counts={'widths':len(widths),'rational_cases':0,'law_comparisons':0,'phase_cells':0,'moment_comparisons':0,'quarter_coefficient_comparisons':0,'half_law_comparisons':0}
    details=[]
    for a in widths:
        n=ceil(a); b=a-n+1
        for p in range(2,n+1):
            counts['rational_cases']+=1
            for h in heights:
                A,ca=distribution(a,p,h,0);B,cb=distribution(a,p,h,1)
                counts['law_comparisons']+=1; counts['phase_cells']+=ca+cb
                for j in range(1,p):
                    assert sum(x*k**j for k,x in enumerate(A))==sum(x*k**j for k,x in enumerate(B)),(a,p,h,j)
                    counts['moment_comparisons']+=1
                if h==F(1,4):
                    expect=[(-1)**(k+1)*b*comb(p,k)/2**(p+3) if k<=p else F(0) for k in range(n+1)]
                    assert [x-y for x,y in zip(A,B)]==expect
                    assert sum(abs(x-y) for x,y in zip(A,B))/2==b/16
                    counts['quarter_coefficient_comparisons']+=n+1
                    details.append({'a':str(a),'r':p-1,'h':str(h),'even':list(map(str,A)),'odd':list(map(str,B)),'TV':str(b/16)})
                if h==F(1,2):
                    assert A==B
                    counts['half_law_comparisons']+=1
    print(json.dumps({'status':'PASS-finite-only','counts':counts,'quarter_examples':details},indent=2))
if __name__=='__main__':main()
