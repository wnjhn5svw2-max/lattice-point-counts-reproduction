"""Independent exact check of B06 cell transport on two different domains.

(A) Integrate raw open grid counts by a line arrangement in the (u,v) square.
(B) In the (t,v) rectangle, clip convex polygons against all simultaneous
arc hits; use inclusion-exclusion on the eight bit patterns. Never use
the claimed signed-law formula as an input to either computation.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache
from math import ceil, factorial, comb
from collections import Counter
import json

ZERO, ONE, TOP = Q(0), Q(1), Q(1,4)
C = Counter()

def words(p, side):
    return [w for w in product((0,1), repeat=p) if sum(w)%2 == side]

def profile(x, table, d):
    i = x.__floor__()
    u = x-i
    s = u//d
    if not (0 <= i < len(table[0]) and 0 <= s < len(table)): return ZERO
    w = table[s]
    return (w[i]+int(i==len(w)-1))*min(u-d*s, d*(s+1)-u)/(2*d)

def starts(a,table,d,u):
    # Extra horizontal rows on both sides are filtered by the open width.
    return [profile(u+i,table,d) for i in range(-1,ceil(a)+1) if 0<u+i<a]

def raw(ys,H,v):
    # y in [0,1/2], so q outside the enumerated range cannot contribute.
    return sum(y<v+q<y+H for y in ys for q in range(-1,ceil(H)+2))

def direct(a,table,d,L,R,H):
    mass = Counter()
    if L==R:return mass
    # On each flank all y_i are affine, so each equality with a boundary
    # y_i or y_i+H yields a line in (u,v). Every crossing is a breakpoint.
    for l,r in [(L,(L+R)/2),((L+R)/2,R)]:
        x1,x2 = (2*l+r)/3,(l+2*r)/3
        Y1,Y2 = starts(a,table,d,x1),starts(a,table,d,x2)
        lines = {(ZERO,ZERO),(ZERO,ONE)}
        for y,z in zip(Y1,Y2,strict=True):
            m=(z-y)/(x2-x1)
            b=y-m*x1
            for off in (0,H):
                for q in range(-1,ceil(H)+2):
                    c=b+off-q
                    if min(m*l+c,m*r+c)<=1 and max(m*l+c,m*r+c)>=0:
                        lines.add((m,c))
        cuts = {l,r}
        for (m,b),(n,c) in combinations(sorted(lines),2):
            if n!=m:
                x=(b-c)/(n-m)
                if l<x<r:cuts.add(x)
        cuts=sorted(cuts)
        for x,y in zip(cuts,cuts[1:]):
            u=(x+y)/2
            ys=starts(a,table,d,u)
            vv=sorted({m*u+b for m,b in lines if 0<=m*u+b<=1})
            assert vv[0]==0 and vv[-1]==1
            for v0,v1 in zip(vv,vv[1:]):
                # For each open cell the vertical length is affine in u.
                k=raw(ys,H,(v0+v1)/2)
                mass[k]+=(v1-v0)*(y-x)
                C['direct_positive_cells']+=1
    assert sum(mass.values())==R-L
    return mass

def clip(poly, f):
    out=[]
    for P,Qp in zip(poly,poly[1:]+poly[:1]):
        f0=f(*P);f1=f(*Qp)
        if f0>=0:out.append(P)
        if (f0>0>f1) or (f0<0<f1):
            out.append(tuple(x+f0*(y-x)/(f0-f1) for x,y in zip(P,Qp)))
    return out

def area(poly):
    return abs(sum((x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])),ZERO))/2

@lru_cache(None)
def patterns(h):
    assert h<=1
    rectangle=[(ZERO,ZERO),(TOP,ZERO),(TOP,ONE),(ZERO,ONE)]
    masses={}
    # For h<=1 at most one integer lift of each hit is possible off boundaries.
    for mask in range(7,-1,-1):
        S=[i for i in range(3) if (mask>>i)&1]
        m=ZERO
        for rows in product((0,1),repeat=len(S)):
            poly=rectangle
            for i,q in zip(S,rows):
                poly=clip(poly,lambda t,v:v+q-i*t)
                poly=clip(poly,lambda t,v:i*t+h-v-q)
            m+=area(poly)
        masses[mask]=m-sum(v for k,v in masses.items() if (k&mask)==mask)
        assert masses[mask]>=0
    assert sum(masses.values())==TOP
    return {tuple((k>>i)&1 for i in range(3)):v for k,v in masses.items() if v}

def kernel(w,extra,pattern):
    B,D,E=pattern
    return extra*B + sum((D if x else B) for x in w[:-1]) + (E if w[-1] else D)

def tent_rectangles(p,b):
    K=2**(p-1);d=b/K
    for side in (0,1):
        table=words(p,side)
        for lo,hi,vl,vh in [(Q(-1),Q(2),Q(-1),Q(3)),(Q(1,12),Q(1,6),Q(1,5),Q(3,8)),(Q(-1),Q(3,16),Q(1,2),Q(3,2))]:
            tlen=max(0,min(hi,TOP)-max(lo,0))
            vlen=max(0,min(vh,1)-max(vl,0))
            sums=Counter()
            for s,w in enumerate(table):
                a=s*d;z=(s+1)*d
                cuts={a,(a+z)/2,z}
                for y in (lo,hi):
                    if 0<=y<=TOP:cuts.update((a+2*d*y,z-2*d*y))
                cuts=sorted(cuts)
                ulen=ZERO
                for x0,x1 in zip(cuts,cuts[1:]):
                    u=(x0+x1)/2
                    t=min(u-a,z-u)/(2*d)
                    if lo<t<hi:ulen+=x1-x0
                q=ulen*vlen/b
                assert q==4*tlen*vlen/K
                C['conditional_cells']+=1
                for mask in range((1<<p)-1):
                    sums[mask,tuple(x for i,x in enumerate(w) if (mask>>i)&1)]+=q
            for mask in range((1<<p)-1):
                for bits in product((0,1),repeat=mask.bit_count()):
                    assert sums[mask,bits]==4*tlen*vlen/(2**len(bits))
                    C['conditional_bit_patterns']+=1

def run():
    examples={}
    delta=Q(1,113)
    widths=[1+delta,2-delta,Q(2),2+delta,Q(3),3+delta,4-delta,Q(4),4+delta,Q(11,2)]
    heights=[Q(-1,8),ZERO,TOP,Q(1,2),Q(7,8),ONE,Q(5,4),Q(2),Q(25,8)]
    for p in range(1,7):
        for b in [delta,1-delta,ONE]:tent_rectangles(p,b)
    assert patterns(TOP)[(0,1,0)]==Q(1,64)
    assert (0,1,0) not in patterns(Q(1,2))
    for a in widths:
        n=ceil(a);b=a-n+1
        for p in sorted({2,min(4,n)}):
            K=2**(p-1);d=b/K;extra=n-p
            C['width_p_pairs']+=1
            for side in (0,1):
                table=words(p,side)
                for j in range(K+1):
                    u=d*j
                    if u==1: continue
                    ys=starts(a,table,d,u)
                    assert all(y==0 for y in ys)
                    assert len(ys)==n-int(j in (0,K))
                    C['horizontal_edges']+=1
                assert len(starts(a,table,d,b/2))==n
            for H in heights:
                l=max(0,H.__floor__()) if H>1 else 0
                h=H-l
                P=[]
                for side in (0,1):
                    table=words(p,side)
                    rawlaw=Counter()
                    for s,w in enumerate(table):
                        mass=direct(a,table,d,d*s,d*(s+1),H)
                        expect=Counter()
                        for pat,q in patterns(h).items():
                            expect[l*n+kernel(w,extra,pat)]+=4*d*q
                        assert mass==expect
                        rawlaw.update(mass)
                        C['direct_cells_vs_box']+=1
                    tail=direct(a,table,d,b,ONE,H)
                    expected_tail=Counter()
                    for pat,q in patterns(h).items():
                        expected_tail[(l+pat[0])*(n-1)]+=4*(1-b)*q
                    assert tail==expected_tail
                    assert sum(rawlaw.values())==b and sum(tail.values())==1-b
                    rawlaw.update(tail)
                    assert sum(rawlaw.values())==1
                    assert sum(x*k for k,x in rawlaw.items())==a*max(0,H)
                    C['laws']+=1
                    P.append(rawlaw)
                    if (a,p,H)==(3,3,TOP) or (a,p,H)==(3,3,Q(1,2)):
                        examples.setdefault(str(H),[]).append([str(rawlaw[i]) for i in range(4)])
                diff=lambda j:sum((P[0][i]-P[1][i])*i**j for i in sorted(P[0].keys()|P[1].keys()))
                for j in range(p):
                    assert diff(j)==0
                    C['low_moments_including_zero']+=1
                if H==Q(1,2):assert P[0]==P[1]
                if H in (TOP,Q(5,4)):
                    den=2**(p+3)
                    assert diff(p)==(-1)**(p-1)*b*factorial(p)/den
                    for i in range(n*(l+1)+2):
                        x=i-l*n
                        q=(-1)**(x+1)*b*comb(p,x)/den if 0<=x<=p else ZERO
                        assert P[0][i]-P[1][i]==q
                        C['quarter_and_shift_atoms']+=1
                    assert sum(abs(P[0][i]-P[1][i]) for i in P[0].keys()|P[1].keys())/2==b/16
                    C['nonzero_top_moment']+=1
                for pat in patterns(h):
                    for j in range(p):
                        for m in (0,1,7):
                            assert sum((-1)**side*sum((m+kernel(w,extra,pat))**j for w in words(p,side)) for side in (0,1))==0
                            C['pointwise_shifted_power_sums']+=1
    assert examples['1/4']==[['19/32','3/16','3/32','1/8'],['39/64','9/64','9/64','7/64']]
    assert examples['1/2']==[['11/32','5/32','5/32','11/32']]*2
    # Specific false extensions: replacing M with n in individual tall counts,
    # treating the full-cell formula as true at u=0, drawing V independently
    # at each column, or discarding endpoint exceptions at half height.
    table=words(2,0)
    a=Q(3,2);d=Q(1,4)
    y0=starts(a,table,d,ZERO)
    yt=starts(a,table,d,Q(3,4))
    assert raw(y0,TOP,Q(1,8))==1 and kernel(table[0],0,(1,1,1))==2
    assert raw(yt,Q(5,4),Q(1,8))==2 and 2+raw(yt,TOP,Q(1,8))==3
    # Conditional on any fixed starts, iid V gives two independent Bernoulli(1/4).
    p0iid=(1-TOP)**2
    assert p0iid==Q(9,16)
    half=[sum(2**kernel(w,0,(0,1,0)) for w in words(2,s)) for s in (0,1)]
    assert half==[4,5] # t=1/4, v=1/2, h=1/2: hit pattern (0,1,0)
    return dict(status='PASS',counts=dict(C),widths=list(map(str,widths)),heights=list(map(str,heights)),
        width_three=examples,negative_controls={'u_zero_actual_vs_if_full':[1,2],
        'tail_actual_vs_if_shift_by_ceil':[2,3],'iid_vertical_full_group_empty_both':str(p0iid),
        'half_endpoint_even_odd_pgf_sums_at_2':half,'conditional_overlap':'1/16','unnormalized_overlap':'1/64'})

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Requires assertions')
    print(json.dumps(run(),sort_keys=True,indent=2))
