"""B05 finite audit of translated open bands by exact phase-square areas."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, pairwise
from math import floor, ceil
import json

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# Nodes are extended to x=0,a only to describe the limiting affine segments.
SHAPES = {
    "zero_columns": [(0, "-9/8"), ("1/4", "1/4"), ("2/3", "-5/8")],
    "unit_fold": [(0, "-1/2"), ("3/5", "3/4"), (1, "-1/4")],
    "split": [(0, "-3/5"), ("2/5", "1/4"), (1, "-3/8"), ("5/3", "-7/8")],
    "integer": [(0, 0), ("1/3", "2/3"), (1, -1), (2, "-5/6"), (3, "-4/3")],
    "crossing": [(0, "-4/3"), ("2/3", "3/4"), ("7/4", "-5/8"), ("11/4", "2/3")],
    "coincident": [(0, "-7/6"), ("7/2", "7/3")],
}
RESIDUES = (F(1, 7), F(1, 3), F(1, 2), F(2, 3), F(6, 7))
LEVELS = (0, 1, 3)
TOTALS = Counter()

def frac(x):
    return x - floor(x)

def val(line, u):
    return line[0] * u + line[1]

def affine(nodes, u):
    """One affine function of U for each active integral abscissa shift."""
    lines = []
    for i in range(-1, ceil(nodes[-1][0]) + 1):
        x = u + i
        if 0 < x < nodes[-1][0]:
            for (x1, y1), (x2, y2) in pairwise(nodes):
                if x1 <= x <= x2:
                    m = (y2-y1)/(x2-x1)
                    lines.append((m, y1 + m*(i-x1)))
                    break
            else:
                raise AssertionError(x)
    return lines

def cuts(edges, left, right):
    """Split whenever two edges, including baseline 0, agree mod 1."""
    points = {left, right}
    for (a, b), (c, d) in combinations(edges, 2):
        if a == c:
            continue
        m, t = a-c, b-d
        x, y = sorted((m*left+t, m*right+t))
        for q in range(floor(x)+1, ceil(y)):
            r = (q-t)/m
            assert left < r < right
            points.add(r)
    return sorted(points)

def observations(nodes, height):
    """P(M=j,N_t=k); count integer lifts separately even at t>1."""
    a = nodes[-1][0]
    qmin = floor(min(y for _, y in nodes))
    qmax = ceil(max(y for _, y in nodes) + height)
    res = Counter()
    ucuts = {F(0), F(1)} | {frac(x) for x, _ in nodes}
    for left, right in pairwise(sorted(ucuts)):
        active = affine(nodes, (left+right)/2)
        j = len(active)
        edges = {(F(0), F(0))}
        edges |= {(m,b+delta) for m,b in active for delta in (F(0), height)}
        for u0, u1 in pairwise(cuts(sorted(edges), left, right)):
            TOTALS["strips"] += 1
            u = (u0+u1)/2
            ys = [val(line,u) for line in active]
            phases = {frac(val(line,u)) for line in edges} | {F(1)}
            for v0, v1 in pairwise(sorted(phases)):
                v = (v0+v1)/2
                lifts = [(i,q) for q in range(qmin,qmax) for i,y in enumerate(ys)
                         if y < q+v < y+height]
                num = len(lifts)
                delta = (u1-u0)*(v1-v0)
                assert delta > 0
                res[j,num] += delta
                TOTALS["cells"] += 1
                TOTALS["negative_row_cells"] += any(q<0 for i,q in lifts)
                TOTALS["zero_column_cells"] += j == 0
                TOTALS["above_small_cap_cells"] += num > ceil(a)
                # Independent check of (10) at one point in each open cell.
                ell = floor(height)
                h = frac(height)
                small = sum(y < v+q < y+h for y in ys for q in range(qmin,qmax))
                assert num == small+ell*j
                if h and ell == 0:
                    rotated = frac(v-h)
                    misses = sum(y < rotated+q < y+1-h for y in ys
                                 for q in range(qmin, qmax+1))
                    assert small+misses == j
                    TOTALS["common_rotation_cells"] += 1
    assert sum(res.values()) == 1
    assert sum(v*k for (j,k),v in res.items()) == a*height
    m, alpha = floor(a), frac(a)
    assert sum(v for (j,k),v in res.items() if j==m) == 1-alpha
    assert sum(v for (j,k),v in res.items() if j==m+1) == alpha
    TOTALS["direct_laws"] += 1
    return res

def marginal(joint):
    out = Counter()
    for (j,k),v in joint.items():
        out[k] += v
    return out

def recover_moments(law, n):
    # Interpolate the indicators from mass 1 and positive raw moments.
    assert max(law) <= n
    moments = [F(1)] + [sum(v*k**d for k,v in law.items()) for d in range(1,n+1)]
    out = Counter()
    for k in range(n+1):
        coeff = [F(1)]
        for i in range(n+1):
            if k != i:
                coeff = [(c-i*d)/(k-i) for c,d in zip([F(0)]+coeff, coeff+[F(0)])]
        out[k] = sum(x*y for x,y in zip(coeff,moments))
    assert out == law
    TOTALS["moment_recoveries"] += 1
    return out

def p_eval(p, z):
    return sum(c*z**k for k,c in p.items())

def invert(p,q,m):
    # Coefficients of (z-1)A=z^(m+1)Q(1/z)-P.
    A, B = Counter(), Counter()
    for k in range(m+1,0,-1):
        A[k-1] = q[m+1-k] - p[k] + A[k]
    assert -A[0] == q[m+1] - p[0]
    for k in range(m+2):
        B[k] = p[k]-A[k]
    for z in map(F, ["-2", "-1/3", "1/4", "7/6", 3]):
        assert p_eval(A,z) == (z**(m+1)*p_eval(q,1/z)-p_eval(p,z))/(z-1)
        assert p_eval(B,z) == p_eval(p,z)-p_eval(A,z)
        TOTALS["equation9_evaluations"] += 1
    return Counter({(j,k):v for j,P in [(m,A),(m+1,B)] for k,v in P.items() if v})

def shift(grouped, ell):
    return Counter({(j, k+ell*j):v for (j,k),v in grouped.items()})

def dyad(nodes):
    a = nodes[-1][0]
    # The second profile is -psi(x) + x - 1/5, with a non-integral offset.
    # Reflection in y and an integral shear induce a measure-preserving
    # map of phase space for each height. Direct laws are computed anew.
    return nodes, [(x,-y+x-F(1,5)) for x,y in nodes]

def one(nodes):
    a = nodes[-1][0]
    n, m = ceil(a), floor(a)
    joint = {ell+h: observations(nodes,ell+h)
             for h in (F(0),)+RESIDUES for ell in LEVELS}
    laws = {t:marginal(J) for t,J in joint.items()}
    thin = {h:recover_moments(laws[h],n) for h in RESIDUES}
    pred0 = Counter({(m,0):1-frac(a),(m+1,0):frac(a)})
    for h in (F(0),)+RESIDUES:
        groups = pred0 if not h else invert(thin[h], thin[1-h], m)
        assert groups == joint[h]
        if h:
            assert Counter({(j,j-k):v for (j,k),v in groups.items()}) == joint[1-h]
            TOTALS["separations"] += 1
        for ell in LEVELS[1:]:
            assert shift(groups,ell) == joint[h+ell]
            TOTALS["positive_integer_shifts"] += 1
            if not h:
                TOTALS["integer_height_laws"] += 1
    return laws

def show(p):
    return [str(p[k]) for k in range(max(p)+1)]

def controls():
    # Width 3/2, height 1/4. Artificial independent M and N_h.
    base = [(F(0),F(0)),(F(3,2),F(0))]
    h = F(1,4)
    small = marginal(observations(base,h))
    thick = marginal(observations(base,1+h))
    independent = Counter()
    for k,v in small.items():
        for j in (1,2):
            independent[j+k] += v/2
    assert independent != thick
    # Same profile for all short heights, but change slope at the target.
    changed = marginal(observations([(F(0),F(0)),(F(3,2),F(3,4))],1+h))
    assert changed != thick
    return {"horizontal_3/2_at_1/4":show(small),"correct_5/4":show(thick),
            "independent_shift_5/4":show(independent),"varying_profile_5/4":show(changed)}

def main():
    records = []
    for label, nodes in SHAPES.items():
        p,q = dyad([(F(x),F(y)) for x,y in nodes])
        lp,lq = one(p),one(q)
        assert lp == lq
        TOTALS["paired_laws"] += len(lp)
        records.append(dict(name=label, nodes=nodes, laws={str(t):show(lp[t]) for t in sorted(lp)}))
    assert TOTALS["zero_column_cells"] and TOTALS["above_small_cap_cells"]
    assert TOTALS["negative_row_cells"]
    counts = dict(TOTALS)
    wrong = controls()
    print(json.dumps(dict(status="PASS", counts_excluding_controls=counts,
        negative_controls=wrong, profiles=records),indent=2))
if __name__=="__main__":
    main()
