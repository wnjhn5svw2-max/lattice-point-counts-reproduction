"""Independent exact phase-square integration of explicit open translated bands.
No use of submitted scripts, column-count laws, shift identities, or parity
difference formula for generation of the mass vectors. Python standard library.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import product, combinations
from math import ceil, factorial, comb
import json

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
Z, O, H, Q = R(0), R(1), R(1,2), R(1,4)
stats = Counter()

def hinges(L, d, x):
    def pos(y): return max(Z,y)
    return (pos(x-L) - 2*pos(x-L-d/2) + pos(x-L-d))/(2*d)

def wordlist(p, parity):
    words=[w for w in product([0,1],repeat=p) if sum(w)%2==parity]
    # An independent permutation on the odd side, except for the R3 table.
    return words

def heights(u,i,words,d):
    # Direct evaluation of R3 §3.2. Endpoints can be assigned to either cell.
    s=int(u//d)
    if s>=len(words) or i>=len(words[0]):return Z
    m = words[s][i]+int(i==len(words[0])-1)
    return m*min(u-s*d,(s+1)*d-u)/(2*d)

def columns(a,u):
    return tuple(i for i in range(-1,ceil(a)+2) if 0<u+i<a)

def check_knots(a,r,words):
    p,K=r+1,len(words)
    b=a-ceil(a)+1; d=b/K
    points={Z,b,O}|{s*d/2 for s in range(2*K+1)}
    for u in points:
        cols=columns(a,u)
        if Z<u<b:assert len(cols)==ceil(a)
        if b<=u<O:assert len(cols)==ceil(a)-1
        if u==Z:assert len(cols)==ceil(a)-1
        for j in range(ceil(a)+1):
            by_hinges=sum((words[s][i]+(i==p-1))*hinges(i+s*d,d,j+u)
                          for i in range(p) for s in range(K))
            assert by_hinges==heights(u,j,words,d)
            if u>=b or u==0 or j>=p:assert by_hinges==0
            stats["hinge_readouts"]+=1
    assert heights(b,ceil(a)-1,words,d)==0

def distribution(a,r,h,words):
    # For fixed U each vertical edge is an affine function of U between
    # consecutive tent knots. Split at every ordering change of these edges
    # and of V=0,1. On each strip exact integration uses its midpoint.
    n=ceil(a); b=a-n+1; d=b/len(words)
    knots=sorted({O}|{s*d/2 for s in range(2*len(words)+1)})
    law=Counter()
    for l,u in zip(knots,knots[1:]):
        cols=columns(a,(l+u)/2)
        # Each offset is in [0,1/2]. All relevant q for the open interval
        # y < V+q < y+h belong to the finite list below. No floor(h) rule.
        qrange=range(-1,ceil(h)+2)
        edges={(Z,Z),(O,O)}
        for i in cols:
            y0=heights(l,i,words,d);y1=heights(u,i,words,d)
            for q in qrange:
                for add in (Z,h):
                    a0,a1=y0+add-q,y1+add-q
                    if max(a0,a1)>=0 and min(a0,a1)<=1:edges.add((a0,a1))
        divs={Z,O}
        for (x0,x1),(y0,y1) in combinations(edges,2):
            if (x0-y0)*(x1-y1)<0:
                divs.add((x0-y0)/(x0-y0-x1+y1))
        divs=sorted(divs)
        for left,right in zip(divs,divs[1:]):
            t=(left+right)/2
            U=l+(u-l)*t
            assert cols==columns(a,U)
            cuts=sorted({max(Z,min(O,x+(y-x)*t)) for x,y in edges})
            offsets=[heights(U,i,words,d) for i in cols]
            for low,high in zip(cuts,cuts[1:]):
                V=(low+high)/2
                N=sum(y<V+q<y+h for y in offsets for q in qrange)
                law[N]+=(right-left)*(u-l)*(high-low)
                stats["phase_cells"]+=1
                if N>n:stats["above_small_cap"]+=1
                if U>=b:stats["tail_cells"]+=1
    assert sum(law.values())==1
    assert sum(i*x for i,x in law.items())==a*h
    stats["laws"]+=1
    return law

def raw(P,j):return sum(x*i**j for i,x in P.items())

def test():
    results={}
    examples=[(R(1001,1000),1),(R(2),1),(R(2999,1000),1),(R(2999,1000),2),
              (R(3),2),(R(3001,1000),1),(R(3001,1000),2),(R(3001,1000),3),
              (R(17,4),3),(R(9,2),4)]
    for a,r in examples:
        n,p=ceil(a),r+1
        b=a-n+1
        words=[wordlist(p,e) for e in (0,1)]
        if a!=3:words[1].reverse()
        for W in words:
            assert len(W)==2**r
            check_knots(a,r,W)
        for h in [Z,R(1,9),Q,H,R(7,8),O,R(5,4),R(2),R(13,4)]:
            P,D=[distribution(a,r,h,W) for W in words]
            for j in range(p):
                assert raw(P,j)==raw(D,j)
                stats["low_moment_pairs"]+=1
            if h in (Z,H,O,R(2)):assert P==D
            if h==Q:
                c=(-1)**r*b/2**(r+4)
                assert raw(P,p)-raw(D,p)==c*factorial(p)
                assert set(P)|set(D)<=set(range(n+1))
                for k in range(n+3):assert P[k]-D[k]==(-1)**(k+1)*b*comb(p,k)/2**(r+4)
                assert sum(abs(P[k]-D[k]) for k in range(n+1))/2==b/16
                assert sum(P[k]-D[k] for k in range(1,n+1,2))==b/16
                stats["quarter_pairs"]+=1
            if a==3 and h in (Q,H):
                den=64 if h==Q else 32
                expected=([38,12,6,8],[39,9,9,7]) if h==Q else ([11,5,5,11],)*2
                for prob,numerators in zip((P,D),expected):
                    assert [den*prob[i] for i in range(4)]==numerators
                    if h==Q:
                        assert raw(prob,1)==R(3,4) and raw(prob,2)-raw(prob,1)**2==R(9,8)
                results[str(h)]=[[str(prob[i]) for i in range(4)] for prob in (P,D)]
    # Endpoint failure controls: strict intervals, not closed intervals.
    for h,t,v in [(Q,R(3,16),Q),(Q,R(3,16),R(3,8)),(H,Q,H)]:
        A,B,C=[int(x<v<x+h) for x in [Z,t,2*t]]
        assert (A-B)*(B-C)==-1 and not h<v<2*t
        stats["overlap_endpoint_failures"]+=1
    assert columns(R(3),0)==(1,2) and columns(R(5,2),H)==(0,1)
    assert len(columns(R(5,2),Q))==3
    # The signed overlap is positive in magnitude at h=1/4, t=3/16,
    # V=5/16. A model with independently resampled vertical phases instead
    # assigns both classes exactly the binomial law at integer width three.
    assert [int(x<R(5,16)<x+Q) for x in [Z,R(3,16),R(3,8)]]==[0,1,0]
    assert (1-Q)**3==R(27,64) and str((1-Q)**3) not in [v[0] for v in results[str(Q)]]
    return dict(status="PASS",cases=[[str(a),r] for a,r in examples],counts=stats,
                width_three_absolute_laws=results,independent_phase_empty_probability="27/64")
if __name__=='__main__':print(json.dumps(test(),sort_keys=True,indent=2))
