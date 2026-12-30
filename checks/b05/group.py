"""Independent exact controls for J4C Groups, GroupIntegral, Profile. Python 3.12."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, pairwise
from math import floor, ceil
import json

if not __debug__:
    raise SystemExit("Use assertions")

W = tuple(map(Q, ('1/8','2/3','1','8/7','7/4','2','17/8','8/3','3','13/4')))
H = tuple(Q(i,6) for i in range(7))
X = tuple(map(Q, ('-2','0','2/3','1','3')))
S = Counter()

def atomic():
    # Position of weight zero deliberately permits violations on a null set.
    w = (0,1,2,3)
    for y in product(range(4),repeat=4):
        for e in range(16):
            I = [i for i in range(4) if (e>>i)&1]
            for j in range(4):
                p = [sum(w[i] for i in I if y[i]==k) for k in range(j+1)]
                sup = all(y[i]<=j for i in I if w[i])
                S['atomic_cases']+=1
                assert (sum(p)==sum(w[i] for i in I))==sup
                if sup:
                    S['atomic_supported']+=1
                    if any(y[i]>j for i in I):
                        S['null_violations_ignored']+=1
                    for x in (-2,0,1,3):
                        assert sum(a*x**k for k,a in enumerate(p))==sum(w[i]*x**y[i] for i in I)
                else:
                    S['truncations_detected']+=1
                    assert sum(p)<sum(w[i] for i in I)

def columns(a,t):
    # Horizontal indices chosen directly over Z, with no floor/phase case split.
    return [i for i in range(-2,ceil(a)+2) if 0<t+i<a]

def affine(a,s,x):
    if s=='flat':
        return Q(0),Q(0)
    if s=='line':
        return Q(1,3),Q(-7,4)
    p=Q(2,5)*a
    m=Q(5,4) if x<=p else Q(-7,6)
    return m,(Q(5,4)-m)*p-Q(3,2)

def levels(a,s,t):
    return [m*(t+i)+b for i in columns(a,t) for m,b in (affine(a,s,t+i),)]

def count(ys,v,h):
    # The brute-force vertical search uses the open inequalities, even for tall strips.
    return sum(y<v+k<y+h for y in ys for k in range(floor(y)-1,ceil(y+h)+1))

def law(a,s,h):
    """Exact (M,N) masses and direct group integrals from a planar line arrangement."""
    mass=Counter();ev=Counter()
    cuts={Q(0),Q(1),a%1}
    if s=='bend':
        cuts.add((Q(2,5)*a)%1)
    for l,r in pairwise(sorted(cuts)):
        t=(l+r)/2
        lines={(Q(0),Q(0)),(Q(0),Q(1))}
        for i in columns(a,t):
            m,b=affine(a,s,t+i)
            for c in (b+m*i,b+m*i+h):
                lo,hi=sorted((m*l+c,m*r+c))
                for k in range(ceil(lo-1),floor(hi)+1):
                    lines.add((m,c-k))
        breaks={l,r}
        for (m,b),(n,d) in combinations(sorted(lines),2):
            if m!=n:
                u=(d-b)/(m-n)
                if l<u<r and 0<=m*u+b<=1:
                    breaks.add(u)
        for lo,hi in pairwise(sorted(breaks)):
            t=(lo+hi)/2
            ys=levels(a,s,t);j=len(ys)
            vertical=sorted({m*t+b for m,b in lines if 0<=m*t+b<=1})
            assert vertical[0]==0 and vertical[-1]==1
            for bot,top in pairwise(vertical):
                v=(bot+top)/2;w=(hi-lo)*(top-bot)
                k=count(ys,v,h)
                S['positive_cells']+=1
                mass[j,k]+=w
                for x in X:
                    ev[j,x]+=w*x**k
                if h<=1:
                    assert k<=j
                if 0<h<1:
                    assert count(ys,(v-h)%1,1-h)+k==j
                    S['rotation_cells']+=1
    assert sum(mass.values())==1 and sum(w*k for (j,k),w in mass.items())==a*h
    m=floor(a)
    assert all(j in (m,m+1) for j,k in mass)
    assert ev[m,1]==1-(a-m) and ev[m+1,1]==a-m
    S['integrated_laws']+=1
    return mass,ev

def check(a,s):
    base={h:law(a,s,h) for h in H}
    m=floor(a)
    for h,(p,ev) in base.items():
        for j in range(ceil(a)+2):
            for x in X:
                assert sum(p[j,k]*x**k for k in range(j+1))==ev[j,x]
                S['part_evaluations']+=1
            if 0<h<1:
                q=base[1-h][0]
                assert all(q[j,k]==p[j,j-k] for k in range(j+1))
                S['reflections']+=1
        if h==1:
            continue
        for ell in (1,3):
            high,rev=law(a,s,ell+h)
            assert {(j,ell*j+k):w for (j,k),w in p.items()}==dict(high)
            S['mixture_comparisons']+=1
            if h==0:
                assert all(k==ell*j for j,k in high)
                S['integer_comparisons']+=1
            for x in X:
                for j in (m,m+1):
                    assert rev[j,x]==x**(ell*j)*ev[j,x]
                    S['shifted_evaluations']+=1
    return base

def main():
    atomic()
    results={}
    for a in W:
        m=floor(a);alpha=a-m
        assert len(columns(a,Q(0)))==ceil(a)-1
        if alpha:
            assert len(columns(a,alpha))==m and len(columns(a,alpha/2))==m+1
            S['fractional_right_boundary']+=1
        else:
            assert len(columns(a,Q(0))) not in (m,m+1)
            S['integer_zero_exceptions']+=1
        for s in ('flat','line','bend'):
            results[a,s]=check(a,s)
    # Substitute a height-dependent lower edge in place of a fixed one.
    # Groups of size 2 detect a failure of the full reflected probability law.
    flat=results[Q(2),'flat'][Q(1,2)][0]
    line=results[Q(2),'line'][Q(1,2)][0]
    assert flat[2,1]==0 and line[2,1]==Q(2,3)
    h=Q(1,3)
    p=results[Q(2),'flat'][h][0];q=results[Q(2),'line'][1-h][0]
    assert p[2,1]==0 and q[2,1]==Q(2,3)
    # Disallow hidden unit normalization and loss of the zero-column group.
    p=results[Q(2,3),'bend'][Q(1,2)][0]
    assert p[0,0]==Q(1,3) and p[1,0]==p[1,1]==Q(1,3)
    # Explicit endpoint failure of the integer increment and of the complement sum.
    assert count([Q(0)],Q(0),1)==0
    assert count([Q(0)],h,h)+count([Q(0)],Q(0),1-h)==0
    # Positive-measure failure of the wrong rotation +h instead of -h.
    v=Q(1,6)
    assert count([Q(0)],v,h)+count([Q(0)],(v+h)%1,1-h)==2
    assert count([Q(0)],v,h)+count([Q(0)],(v-h)%1,1-h)==1
    print(json.dumps(dict(status='PASS',widths=list(map(str,W)),counts=dict(S),
          controls=dict(width_two_changing_profile_middle_mass=['0','2/3'],
          width_two_thirds_P00_P10_P11=['1/3','1/3','1/3'],
          rotations_minus_plus=[1,2],flat_endpoint_failures=2)),indent=2,sort_keys=True))

if __name__=='__main__':main()
