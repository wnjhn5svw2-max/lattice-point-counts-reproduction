"""J4D-B06: exact signed laws by column subset intersection and binomial inversion.

The tilted common phase V lies on [0,1). For h <= 1/2 and a fixed word,
column arc endpoints are in [0,1]. A subset with spread q of its slope
coefficients has common length (h - q*t)_+, integrated directly. We do
not use the signed parity factorization or insert its predicted answer
in the law reconstruction. Only standard-library exact arithmetic is used.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, factorial
from functools import lru_cache
from collections import Counter
import json

H4, H2, EPS = F(1,4), F(1,2), F(1,131072)

@lru_cache(None)
def overlap(h, q):
    upper = min(H4,h/q) if q else H4
    return (upper*h-q*upper**2/2)/H4

@lru_cache(None)
def full_group(n, p, parity, h, correct_last=True):
    assert 0 <= h <= H2 and 2 <= p <= n
    hist = Counter()
    K = 0
    for bits in product((0,1),repeat=p):
        if sum(bits)%2 != parity:
            continue
        K += 1
        starts = list(bits)+[0]*(n-p)
        if correct_last:
            starts[p-1] += 1
        for j in range(1,n+1):
            for sub in combinations(starts,j):
                hist[j,max(sub)-min(sub)] += 1
    assert K == 2**(p-1)
    B = [F(1)]
    for j in range(1,n+1):
        assert sum(hist[j,q] for q in range(3)) == K*comb(n,j)
        B.append(sum(hist[j,q]*overlap(h,q) for q in range(3))/K)
    mass = tuple(sum((-1)**(j-k)*comb(j,k)*B[j] for j in range(k,n+1)) for k in range(n+1))
    assert min(mass)>=0 and sum(mass)==1
    return mass

def law(a,r,e,h):
    n=ceil(a)
    b=a-n+1
    masses = [b*v for v in full_group(n,r+1,e,h)]
    # All n-1 tail columns have offset zero and use the very same V.
    masses[0] += (1-b)*(1-h)
    masses[n-1] += (1-b)*h
    assert min(masses)>=0 and sum(masses)==1
    assert sum(k*v for k,v in enumerate(masses)) == a*h
    return tuple(masses)

def raw(mass,j):
    return sum(v*k**j for k,v in enumerate(mass))

def eval_pgf(mass,z):
    return sum(v*z**k for k,v in enumerate(mass))

def run():
    cnt=Counter()
    samples={}
    controls={}
    assert overlap(H4,2)==F(1,16)
    unnormalized=F(1,2)*(H4-H4/2)*H4
    assert unnormalized==F(1,64) and unnormalized/H4==F(1,16)
    for n in range(2,9):
        for b in (EPS,F(1,3),1-EPS,F(1)):
            a=n-1+b
            assert ceil(a)==n and 0<b<=1
            for r in range(1,n):
                p=r+1
                P,Q=(law(a,r,e,H4) for e in (0,1))
                P2,Q2=(law(a,r,e,H2) for e in (0,1))
                assert P2==Q2
                gap=[u-v for u,v in zip(P,Q)]
                c=(-1)**r*b/2**(r+4)
                assert gap[0]==-b/2**(r+4)<0
                for k in range(n+4):
                    obs=gap[k] if k<=n else F(0)
                    assert obs==(-1)**(k+1)*b*comb(p,k)/2**(r+4)
                    cnt["atom_checks"]+=1
                    cnt["p_lt_k_le_n"]+=int(p<k<=n)
                    cnt["k_above_n"]+=int(k>n)
                for j in range(p):
                    assert raw(P,j)==raw(Q,j)
                    cnt["low_raw_moments_including_zero"]+=1
                assert raw(P,p)-raw(Q,p)==c*factorial(p)
                for x in (F(-5,3),F(-1),F(0),F(1,5),F(1),F(2)):
                    assert eval_pgf(P,x)-eval_pgf(Q,x)==c*(x-1)**p
                    cnt["pgf_checks"]+=1
                tv=sum(map(abs,gap))/2
                # Every event has the same mass as its intersection with {0,...,n}.
                vals=[F(0)]
                for v in gap:vals+=[w+v for w in vals]
                assert max(map(abs,vals))==tv==b/16
                assert sum(gap[1::2])==tv and sum(gap[0::2])==-tv
                cnt["events_checked"]+=len(vals)
                cnt["witness_pairs"]+=1
                cnt["laws_reconstructed"]+=4
                cnt["r_eq_1"]+=int(r==1)
                cnt["extra_columns"]+=int(n>p)
                if r==1 and n in (2,3):
                    samples[str(a)]={"b":str(b),"quarter_empty_gap":str(gap[0]),"tv":str(tv),"second_raw_gap":str(raw(P,p)-raw(Q,p))}
                assert -gap[0]!=gap[0] and 4*gap[0]!=gap[0]
                if b!=1:assert gap[0]/b!=gap[0]
    # Arithmetic of the three independent absolute vectors of R3.
    assert law(F(3),2,0,H4)==tuple(F(k,64) for k in (38,12,6,8))
    assert law(F(3),2,1,H4)==tuple(F(k,64) for k in (39,9,9,7))
    assert law(F(3),2,0,H2)==law(F(3),2,1,H2)==tuple(F(k,32) for k in (11,5,5,11))
    # Removing the special last-column offset breaks half-height equality.
    wrong=[full_group(2,2,e,H2,False) for e in (0,1)]
    assert wrong[0]!=wrong[1]
    controls["ordinary_last_column_at_half"]=[[str(x) for x in row] for row in wrong]
    # A quarter-height atom difference alone does not identify either law.
    A,B=(law(F(3),2,e,H4) for e in (0,1))
    perturb=[F(x,128) for x in (1,-3,3,-1)]
    A1,B1=([v+d for v,d in zip(X,perturb)] for X in (A,B))
    assert min(A1+B1)>=0 and sum(A1)==sum(B1)==1
    assert [x-y for x,y in zip(A,B)]==[x-y for x,y in zip(A1,B1)]
    assert all(raw(A,j)==raw(A1,j) and raw(B,j)==raw(B1,j) for j in range(3))
    assert A[0]!=A1[0] and B[0]!=B1[0]
    controls["distinct_abstract_vectors_preserve_gap_mean_variance"]=[[str(x) for x in row] for row in (A1,B1)]
    # Single-law shift: at height one the true mean is a, not ceil(a).
    a=F(3,2)
    assert (a-ceil(a)+1)*2+(ceil(a)-a)*1==a!=ceil(a)
    controls["single_law_using_l_n_at_height_one"]={"true_mean":"3/2","wrong_mean":"2"}
    assert F(2)-ceil(F(2))+1!=F(2)%1
    controls["integer_b_is_not_fractional_part"]={"true_b":1,"wrong_b":0}
    return {"status":"PASS","scope":"exact arithmetic over finite test cases","counts":dict(cnt),"examples":samples,"negative_controls":controls}

if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(run(),sort_keys=True,indent=2))
