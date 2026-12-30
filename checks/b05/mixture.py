"""B05 exact stress test, independent of the Lean-generated records. Use Python -B."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, floor, lcm
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
counts = Counter()

def direct(y, v, h):
    # The integer box is intentionally wider on both sides than the test inputs.
    d = lcm(y.denominator, v.denominator, h.denominator)
    lo = int(d * (y-v))
    hi = int(d * (y+h-v))
    assert -16*d < lo <= hi < 27*d
    return tuple(q for q in range(-16, 28) if lo < d*q < hi)

def rows():
    ys = [Q(i,6) for i in range(-19,10)]
    vs = [Q(i,6) for i in range(-3,9)]
    hs = [Q(0), Q(1,12), Q(1,3), Q(1,2), Q(5,6), Q(1), Q(7,4), Q(2)]
    for y, v, h, ell in product(ys, vs, hs, [0,1,2,7]):
        before = direct(y,v,h)
        after = direct(y,v,ell+h)
        for height, actual in ((h,before), (ell+h,after)):
            assert actual == tuple(range(floor(y-v)+1, ceil(y+height-v)))
        counts['row_tuples'] += 1
        counts['with_negative_rows'] += int(any(q < 0 for q in after))
        counts['upper_integer'] += int((y+h-v).denominator == 1)
        counts['lower_integer'] += int((y-v).denominator == 1)
        exceptional = (y-v).denominator == 1 and h == 0 and ell > 0
        assert len(after) == ell+len(before)-int(exceptional)
        if exceptional:
            counts['failure_without_lower_exclusion'] += 1
        if (y-v).denominator != 1:
            counts['under_columnRows_add'] += 1
    assert direct(Q(-2),Q(0),Q(2)) == (-1,)
    assert direct(Q(-1,2),Q(0),Q(1,2)) == ()
    assert direct(Q(-1,2),Q(0),Q(5,2)) == (0,1)
    # Dropping h >= 0 also fails, even with no lower coincidence.
    assert direct(Q(-1,2),Q(0),1+Q(-3,4)) == ()

def slabs(edges):
    edges = sorted(set(edges))
    for l,r in zip(edges, edges[1:]):
        yield l,r,(l+r)/2

def cells(a,c,b,s,h):
    # F(x) = b+s |x-c|. Add cuts for a column entering/leaving and a kink.
    pieces = {Q(0),Q(1)}
    for i in range(-1,6):
        pieces.update(z for z in (a-i,c-i) if 0 < z < 1)
    for l,r,t in slabs(pieces):
        ids = [i for i in range(-1,6) if 0 < i+t < a]
        assert len(ids) == floor(a)+int(t < a-floor(a))
        lines = {(Q(0), Q(0))}
        cuts = {l,r}
        for i in ids:
            m = s if i+t > c else -s
            for off in [0,h]:
                lines.add((m,b+m*(i-c)+off))
        # Include the zero line. The order modulo one is fixed on every slab.
        for (m,b0),(n,b1) in combinations(sorted(lines),2):
            if m == n:
                continue
            f, d = m-n, b0-b1
            low,high = sorted((f*l+d,f*r+d))
            for k in range(floor(low)+1,ceil(high)):
                x = (k-d)/f
                if l < x < r:
                    cuts.add(x)
        for x,y,u in slabs(cuts):
            base = [b+s*abs(i+u-c) for i in ids]
            ends = {(m*u+p)%1 for m,p in lines} | {Q(1)}
            for v0,v1,v in slabs(ends):
                yield base, v, (y-x)*(v1-v0)

def evaluate(p,x):
    return sum(c*x**k for k,c in p.items())

def tall(a,c,b,s,h):
    m = floor(a)
    shifts = [0,1,2,7]
    test_points = [Q(-1),Q(0),Q(2,3),Q(1),Q(2)]
    parts = Counter()
    totals = {ell: Counter() for ell in shifts}
    for base,v,w in cells(a,c,b,s,h):
        counts['phase_cells'] += 1
        j = len(base)
        assert w > 0 and j in (m,m+1)
        small = sum(len(direct(y,v,h)) for y in base)
        assert small <= j
        parts[j,small] += w
        for ell in shifts:
            k = sum(len(direct(y,v,ell+h)) for y in base)
            assert k == ell*j+small
            totals[ell][j,k] += w
    assert sum(parts.values())==1
    assert sum(c0 for (j,k),c0 in parts.items() if j==m+1)==a-m
    for ell in shifts:
        got = Counter()
        predicted = Counter()
        for j in (m,m+1):
            p = {k:w for (g,k),w in parts.items() if g==j}
            q = {k:w for (g,k),w in totals[ell].items() if g==j}
            assert {ell*j+k:w for k,w in p.items()}==q
            for k in range((ell+1)*(m+1)+3):
                assert q.get(k,0) == (p.get(k-ell*j,0) if k >= ell*j else 0)
                counts['coefficient_comparisons'] += 1
            for x in test_points:
                assert evaluate(q,x) == x**(ell*j)*evaluate(p,x)
                counts['group_evaluations'] += 1
            got.update(q)
            predicted.update({ell*j+k:w for k,w in p.items()})
        assert got==predicted and sum(got.values())==1
        assert sum(k*w for k,w in got.items())==a*(ell+h)
        if h==0:
            assert got==Counter({ell*m:1-(a-m)})+Counter({ell*(m+1):a-m})
        counts['laws'] += 1
        counts['integer_height_laws'] += int(h==0)
        counts['above_small_support'] += int(max(got)>ceil(a))
        counts['zero_column_group_laws'] += int(m==0)
        counts['zero_mass_last_group_laws'] += int(a==m)
    return parts,totals

def run():
    rows()
    widths = [Q(1,3),Q(1),Q(3,2),Q(2),Q(13,6),Q(17,5),Q(4)]
    profiles = [(Q(0),Q(-2),Q(0)), (Q(0),Q(1,6),Q(-5,4)),
                (Q(3,4),Q(-3,2),Q(7,5)), (Q(4,3),Q(1,2),Q(-2,3))]
    for a,(c,b,s),h in product(widths,profiles,[Q(0),Q(1,7),Q(1,2),Q(5,6)]):
        p,t=tall(a,c,b,s,h)
        if a==Q(3,2) and s==0 and h==Q(1,2):
            assert p=={(1,0):Q(1,4),(1,1):Q(1,4),(2,0):Q(1,4),(2,2):Q(1,4)}
            assert t[2]=={(1,2):Q(1,4),(1,3):Q(1,4),(2,4):Q(1,4),(2,6):Q(1,4)}
            wrong_independence=sum(w*v for (j,_),w in p.items() for (_,k),v in p.items() if 2*j+k==5)
            assert wrong_independence==Q(1,8)
            assert sum(w for (j,k),w in t[2].items() if k==5)==0
            assert sum(w for (j,k),w in t[2].items() if k<=ceil(a))==Q(1,4)
            assert sum(w for (j,k),w in p.items() if 2*floor(a)+k==6)==0
    return dict(status='PASS',counts=dict(counts),
                example=dict(a='3/2',profile='constant -2',height='5/2',
                             law={'2':'1/4','3':'1/4','4':'1/4','6':'1/4'},
                             wrong_independence_mass_at_5='1/8',wrong_common_shift_mass_at_6='0',
                             wrong_truncation_retained_mass='1/4'))
if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
