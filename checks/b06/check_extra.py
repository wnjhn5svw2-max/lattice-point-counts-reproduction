"""B06 finite implementation diagnostics. Run python3 -B check_extra.py.
No generated values or test outcomes enter the Lean proofs.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from math import ceil, comb, floor

H = Q(1, 4)
EPS = Q(1, 2**40)
CASES = [(1 + EPS, 2), (Q(2), 2), (Q(3), 3), (3 + EPS, 2), (3 + EPS, 4),
         (Q(11, 3), 3), (Q(5), 2), (Q(5), 5), (6 - EPS, 3)]
HEIGHTS = (H, 2*H, Q(5, 7), Q(1), Q(9, 4), Q(17, 6))


def coding(p, e):
    """Order the even and odd cells differently. Fix this order across heights."""
    k = 2**(p-1)
    rows = []
    for s in range(k):
        i = (k-1-s) if e else s
        bits = [(i >> j) & 1 for j in range(p-1)]
        rows.append(tuple(bits + [(e-sum(bits)) % 2]))
    assert len(set(rows)) == k and all(sum(w) % 2 == e for w in rows)
    return rows


def levels(a, words, u, bug=None):
    n = ceil(a)
    b = a - n + 1
    d = b / len(words)
    assert 0 <= u < 1
    s = floor(u / d)
    out = []
    for j in range(-1, n+1):
        x = j + u
        if not (0 < x < a or (bug == 'right_closed' and x == a)):
            continue
        y = Q(0)
        if s < len(words):
            p = len(words[s])
            t = H - abs(u/d - s - 2*H)/2
            if j < p:
                y = t * (words[s][j] + int(j == p-1 and bug != 'last_unshifted'))
            elif bug == 'drop_extra':
                continue
        out.append(y)
    return out


def lattice(ys, h, v, lower_closed=False):
    """One common v in every column. All lower levels belong to [0,1/2]."""
    return sum((y < v+k or (lower_closed and y == v+k)) and v+k < y+h
               for k in range(ceil(h)+1) for y in ys)


def intervals(points):
    xs = sorted(set(points))
    for a, b in zip(xs, xs[1:]):
        yield (a+b)/2, b-a


def tent_cuts(h):
    # The moving row boundaries are m*t or m*t+h mod 1 (m=0,1,2).
    # Order changes only when a difference is integral, including hits at 0.
    r = h % 1
    cuts = {Q(0), H}
    for delta in (-r, Q(0), r):
        for gap in (1, 2):
            for k in (-1, 0, 1):
                t = (delta+k)/gap
                if 0 < t < H:
                    cuts.add(t)
    return cuts


def distribution(a, words, h, counts, bug=None):
    """Midpoint in t integrates affine vertical lengths exactly between cuts."""
    n = ceil(a)
    b = a - n + 1
    d = b / len(words)
    law = [Q(0)] * (n*ceil(h)+1)

    def add(ys, mass):
        breaks = {Q(0), Q(1)} | {q % 1 for y in ys for q in (y, y+h)}
        for v, length in intervals(breaks):
            law[lattice(ys, h, v)] += length * mass
            counts['positive_area_sectors'] += 1

    for s in range(len(words)):
        for t, dt in intervals(tent_cuts(h)):
            left = levels(a, words, (s+2*t)*d, bug)
            right = levels(a, words, (s+1-2*t)*d, bug)
            assert left == right
            assert len(left) == (len(words[s]) if bug == 'drop_extra' else n)
            add(left, 4*d*dt)
    if b < 1:
        tail = levels(a, words, (b+1)/2, bug)
        assert tail == [0]*(n-1)
        add(tail, 1-b)
        counts['tails'] += 1
    assert sum(law) == 1
    return law


def boundary_tests(a, words, counts):
    n = ceil(a)
    b = a - n + 1
    d = b / len(words)
    # Include U=0, U=b when b<1, each internal vertex, every peak, and the tail.
    for i in range(2*len(words)+1):
        u = i*d/2
        if u == 1:
            continue
        ys = levels(a, words, u)
        assert len(ys) == (n if 0 < u < b else n-1)
        if i % 2 == 0:
            assert all(y == 0 for y in ys)
        for h in HEIGHTS:
            for v in sorted({Q(0)} | {q % 1 for y in ys for q in (y, y+h)}):
                expected = sum(ceil(y+h-v) - floor(y-v) - 1 for y in ys)
                assert lattice(ys, h, v) == expected
                counts['endpoint_counts'] += 1


def negative_controls():
    a, p, b = Q(11, 3), 2, Q(2, 3)
    words = [coding(p, e) for e in range(2)]
    bad = {}

    def reject(label, correct, faulty):
        assert correct != faulty, label
        bad[label] = {'baseline': str(correct), 'mutant': str(faulty)}

    edge = levels(a, words[0], b)
    reject('right_closed_count', lattice(edge, H, H/2),
           lattice(levels(a, words[0], b, 'right_closed'), H, H/2))
    reject('lower_closed_count', lattice(edge, 1, Q(0)), lattice(edge, 1, Q(0), True))
    # At U=b all n-1 columns are flat, as on the tail of positive mass.
    # Compute the all-hit probability conditional on the entire tail directly.
    ys = levels(a, words[0], (b+1)/2)
    joint = sum(length for v, length in intervals([Q(0), H, Q(1)])
                if lattice(ys, H, v) == len(ys))
    reject('independent_vertical_phases_tail_all_hit', joint, H**len(ys))

    def pair(bug=None):
        return [distribution(a, w, H, Counter(), bug) for w in words]

    even, odd = pair()
    assert even[0]-odd[0] == -b/32
    missing = pair('drop_extra')[0]
    mean = lambda law: sum(k*q for k, q in enumerate(law))
    assert mean(even)-mean(missing) == (ceil(a)-p)*b*H
    reject('drop_extra_mean', mean(even), mean(missing))
    alt0, alt1 = pair('last_unshifted')
    reject('last_unshifted_empty_difference', even[0]-odd[0], alt0[0]-alt1[0])
    reject('reverse_subtraction_empty_difference', even[0]-odd[0], odd[0]-even[0])
    reject('conditional_mass_used_as_unconditional_tv',
           sum(abs(x-y) for x, y in zip(even, odd))/2, Q(1, 16))
    return bad


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    c = Counter()
    results = []
    sample = {}
    for a, p in CASES:
        n = ceil(a)
        b = a-n+1
        words = [coding(p, e) for e in range(2)]
        for rows in words:
            boundary_tests(a, rows, c)
        for h in HEIGHTS:
            even, odd = (distribution(a, rows, h, c) for rows in words)
            c['law_pairs'] += 1
            if (a, p)==(3,3) and h in (H,2*H):
                expected = [[38,12,6,8],[39,9,9,7]] if h==H else [[11,5,5,11]]*2
                denom = 64 if h==H else 32
                assert [[x*denom for x in law] for law in (even,odd)] == expected
                sample[str(h)] = dict(even=list(map(str,even)),odd=list(map(str,odd)))
            diff = [x-y for x, y in zip(even, odd)]
            assert sum(k*q for k, q in enumerate(even)) == a*h
            for j in range(1, p):
                assert sum(k**j*q for k, q in enumerate(diff)) == 0
                c['moment_equalities'] += 1
            if h == H:
                assert diff == [(-1)**(k+1)*b*comb(p, k)/2**(p+3) for k in range(n+1)]
                assert sum(map(abs, diff))/2 == b/16
                c['quarter_coefficients'] += len(diff)
                results.append({'a': str(a), 'p': p, 'b': str(b), 'extras': n-p,
                                'empty_difference': str(diff[0]), 'tv': str(b/16)})
            if h == 2*H or h == 1:
                assert even == odd
                c['half_law_equalities' if h == 2*H else 'integer_law_equalities'] += 1
    controls = negative_controls()
    print(json.dumps({'status': 'PASS', 'scope': 'finite rational diagnostics only',
                      'widths': len(set(a for a, _ in CASES)), 'cases': len(CASES),
                      'heights': list(map(str, HEIGHTS)), 'counts': c,
                      'width_three_r2':sample, 'quarter': results, 'mutants_rejected': len(controls),
                      'negative_controls': controls}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
