"""Finite checks for B05, with coefficient tuples in ascending order.
All counts are exact. No project code, theorem map or stored output is imported.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for j in range(total + 1):
        for xs in compositions(total - j, slots - 1):
            yield (j,) + xs


def add(left, right):
    return tuple((left[i] if i < len(left) else 0) + (right[i] if i < len(right) else 0)
                 for i in range(max(len(left), len(right))))


def ev(p, x):
    s = 0
    for y in reversed(p):
        s = s * x + y
    return s


def mixed(a, b, ell):
    m = len(a) - 1
    return add((0,) * (ell * m) + a, (0,) * (ell * (m + 1)) + b)


def decode(p, q):
    # q[m+1-i] - p[i] = a[i-1] - a[i], with zero padding.
    m = len(p) - 2
    acc = 0
    coeffs = []
    for i in range(m + 2):
        acc += p[i] - q[m + 1 - i]
        coeffs.append(acc)
    assert coeffs.pop() == 0
    return tuple(coeffs), tuple(v - w for v, w in zip(p, coeffs + [0]))


def check(a, b, tally):
    m = len(a) - 1
    p = add(a, b)
    q = add(a[::-1], b[::-1])
    assert decode(p, q) == (a, b)
    assert (p == q) == (a == a[::-1] and b == b[::-1])
    tally["paired_decodings"] += 1
    for z in [F(-2), F(-1), F(-1, 3), F(1, 2), F(3, 2), F(2)]:
        value = (z**(m+1) * ev(q, 1/z) - ev(p, z)) / (z-1)
        assert value == ev(a, z) and ev(p, z) - value == ev(b, z)
        tally["valid_scalar_evaluations"] += 1
    for ell in [0, 1, 3]:
        t = mixed(a, b, ell)
        oracle = Counter()
        for j, group in [(m, a), (m+1, b)]:
            for k, mass in enumerate(group):
                oracle[ell*j + k] += mass
        assert t == tuple(oracle[i] for i in range((ell+1)*(m+1)+1))
        for z in [F(-2), F(0), F(1), F(3, 2)]:
            assert ev(t, z) == z**(ell*m)*ev(a,z) + z**(ell*(m+1))*ev(b,z)
            tally["shift_evaluations"] += 1
    return p, q


def finite_pairs():
    c = Counter()
    for m in range(5):
        D = 4
        seen = set()
        half = set()
        for row in compositions(D, 2*m+3):
            # Scale both polynomials by D. This does not affect any linear identity.
            a, b = row[:m+1], row[m+1:]
            if sum(b) == D or (m == 0 and not sum(b)):
                continue
            p, q = check(a, b, c)
            assert (p, q) not in seen
            seen.add((p, q))
            if p == q:
                assert p not in half
                half.add(p)
            if m == 0:
                assert a == (D-sum(b),)
                c["width_below_one"] += 1
            if not sum(b):
                assert p == a + (0,)
                c["integer_width"] += 1
        c["mass_table_count"] += len(seen)
        c["symmetric_tables"] += len(half)
    for m in range(3):
        for row in product((-1, 0, 1), repeat=2*m+3):
            check(row[:m+1],row[m+1:],c)
            c["signed_tables"] += 1
    return dict(sorted(c.items()))


def one_law_is_not_a_general_algebraic_input():
    # m=2, common groups of mass 1/2, conditional means 2/3 and 1.
    # These are formal coefficient tables only; no geometric realizability claim.
    seen = {}
    collisions = 0
    witness = None
    for a in compositions(6, 3):
        if sum(i*v for i,v in enumerate(a)) != 4:
            continue
        for b in compositions(6, 4):
            if sum(i*v for i,v in enumerate(b)) != 6:
                continue
            p, q = add(a, b), add(a[::-1], b[::-1])
            if p in seen:
                aa, bb, qq = seen[p]
                assert q != qq
                assert mixed(a,b,1) != mixed(aa,bb,1)
                collisions += 1
                if witness is None:
                    witness = dict(denominator=12, P=p, A=aa, B=bb, Q=qq,
                                   A_prime=a, B_prime=b, Q_prime=q)
            else:
                seen[p] = a,b,q
    assert collisions > 0 and witness
    return dict(repeated_P_after_first=collisions, first_example=witness)


def negative_controls():
    # A=1/2, B=(1+X)/4, m=0, h=1/2: a genuine band of width 1/2.
    a,b = (F(1,2),), (F(1,4), F(1,4))
    p,q = add(a,b), add(a[::-1],b[::-1])
    assert p == q and sum(p) == 1
    # Lean's totalized inverse and division give zero for inverse(0) and t/0.
    assert ev(a,0) != (0 * ev(q,0) - ev(p,0)) / (-1)
    assert ev(a,1) != 0
    assert a[0] > 0   # k=1 > j=0 gives false symmetry with truncated j-k.
    assert mixed(a,b,1) != p  # erroneous use of ell*m in both terms
    # At m=0, allowing degree(A)>m identifies two different decompositions.
    # reflect_n for coefficients above n acts by the identity in Lean.
    def reflect(n, row):
        return row[:n+1][::-1] + row[n+1:]
    bad = (1,1)
    zero = (0,0)
    assert add(bad, zero) == add(zero, bad) and bad != zero
    assert add(reflect(0,bad),reflect(1,zero)) == add(reflect(0,zero),reflect(1,bad))
    # m=0, A=0, B=X^2 violates the degree(B) hypothesis of scalar inversion.
    b2 = (0,0,1)
    z = F(2)
    assert (z*ev(reflect(1,b2),1/z)-ev(b2,z))/(z-1) == F(-7,2)
    # Integer width 1, flat band of height 2. For interior V both rows 0,1 hit.
    # The single group truncated to degree 1 has no mass.
    rows = [k for k in range(-2,4) if 0 < F(1,3)+k < 2]
    assert rows == [0,1] and len(rows) > 1
    assert len([k for k in range(-2,3) if 0 < k < 1]) == 0
    return ["z_zero", "z_one", "k_above_group", "common_shift_exponent",
            "missing_degree_A", "missing_degree_B_scalar", "total_as_tall_pgf",
            "pointwise_integer_height"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(json.dumps(dict(status="PASS", exact_checks=finite_pairs(),
                          algebraic_one_law=one_law_is_not_a_general_algebraic_input(),
                          rejected_weakenings=negative_controls()), indent=2, sort_keys=True))
