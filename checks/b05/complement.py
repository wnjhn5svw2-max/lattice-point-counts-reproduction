"""B05 only. Independent deterministic checks of rotations, open lifts and reflected masses."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import floor, ceil
import json

if not __debug__:
    raise RuntimeError("Run without -O")

def rows(y,v,h):
    # Direct lift enumeration. Pad both ends so even coincident endpoints are tested.
    return tuple(k for k in range(floor(y-v)-1,ceil(y+h-v)+2) if y < v+k < y+h)

def columns(a,t):
    return tuple(i for i in range(-1,ceil(a)+1) if 0 < t+i < a)

def lifts(ys,v,h):
    return tuple(rows(y,v,h) for y in ys)

def pattern(ys,v,h):
    return tuple(bool(q) for q in lifts(ys,v,h))

def test():
    stats=Counter()
    # Integers in units 1/24. y,v may lie outside the basic interval.
    D=24
    for h in range(D+1):
        assert sorted((v-h)%D for v in range(D))==list(range(D))
        for v in range(D):
            assert (v-h)%D == (v + D-h if v<h else v-h)
            stats['rotation_values']+=1
    for y,v,h in product(range(-2*D,2*D+1),range(-D,2*D+1),[0,1,2,7,8,11,12,13,18,23,24,25,2*D]):
        def hit(w,b):
            return any(y < w+k*D < y+b for k in range(-6,7))
        t=(v-y)%D
        z=hit((v-h)%D,D-h)
        assert z==(h<t)
        stats['shifted_arc']+=1
        if not 0<h<D:
            continue
        old=hit(v,h)
        assert old==(0<t<h)
        if t in (0,h):
            assert not old and not z
            stats['boundary_losses']+=1
            continue
        assert old != z
        stats['off_boundary']+=1
        if old==hit((v+h)%D,D-h):
            stats['wrong_sign_failures']+=1
            assert h!=D//2
    # For an arbitrary fixed U, the exact conditional count masses come
    # from partitioning V at ALL projected endpoints, independently at h and 1-h.
    def conditional(ys,h):
        cuts=sorted({Q(0),Q(1)}|{(y+d)%1 for y in ys for d in (0,h)})
        masses=Counter()
        for l,r in zip(cuts,cuts[1:]):
            v=(l+r)/2
            m=lifts(ys,v,h)
            assert all(len(q)<=1 for q in m)
            masses[sum(map(len,m))]+=r-l
            stats['positive_cells']+=1
            stats['negative_row_cells']+=int(any(q and q[0]<0 for q in m))
        assert sum(masses.values())==1
        return masses
    widths=[Q(1,7),Q(2,3),Q(1),Q(11,6),Q(2),Q(7,3),Q(13,4),Q(4)]
    heights=[Q(1,17),Q(1,3),Q(1,2),Q(4,7),Q(7,8)]
    affines=[(Q(0),Q(0)),(Q(1,2),Q(0)),(Q(-1),Q(1,6)),(Q(-5,3),Q(-7,5)),(Q(13,11),Q(-2,3))]
    profiles=[lambda x,m=m,b=b:m*x+b for m,b in affines]
    profiles.append(lambda x:Q(-4,7)+abs(2*x-Q(3,4))-Q(3,2)*abs(x-Q(7,5)))
    for a in widths:
        alpha=a%1
        if alpha:
            assert columns(a,alpha)==tuple(range(floor(a)))
            stats['fractional_boundary']+=1
        for t in sorted({Q(0),alpha,Q(1,8),Q(2,3),Q(7,8)}):
            cols=columns(a,t)
            if a==1:
                assert len(cols)==int(t!=0)
            for f,h in product(profiles,heights):
                ys=tuple(f(t+i) for i in cols)
                j=len(ys)
                p=conditional(ys,h)
                q=conditional(ys,1-h)
                for k in range(j+1):
                    assert q[k]==p[j-k]
                    stats['conditional_coefficients']+=1
                # Check the coupling even at an endpoint. Every such column loses exactly one.
                cuts=sorted({Q(0),Q(1),h}|{(y+d)%1 for y in ys for d in (0,h)})
                points=cuts[:-1]+[(l+r)/2 for l,r in zip(cuts,cuts[1:])]
                for v in points:
                    old=pattern(ys,v,h)
                    new=pattern(ys,(v-h)%1,1-h)
                    missing=tuple((v-y)%1 in (0,h) for y in ys)
                    assert all(int(b)+int(c)==1-int(d) for b,c,d in zip(old,new,missing))
                    assert sum(old)+sum(new)==j-sum(missing)
                    stats['pointwise_probes']+=1
                    stats['simultaneous_boundary']+=int(sum(missing)>1)
                stats['slices']+=1
    # For affine profiles all starts move by the common m*t. Translating V
    # removes that term for fixed column set. Integrate U by exact group lengths.
    for a,h,(m,b) in product(widths,heights,affines):
        alpha=a%1
        cut=sorted({Q(0),alpha,Q(1)})
        polynomials=[]
        for height in (h,1-h):
            mass=Counter()
            for l,r in zip(cut,cut[1:]):
                t=(l+r)/2
                inds=columns(a,t)
                p=conditional(tuple(m*(t+i)+b for i in inds),height)
                assert p==conditional(tuple(m*i+b for i in inds),height)
                for k,v in p.items():
                    mass[len(inds),k]+=(r-l)*v
            assert sum(mass.values())==1
            polynomials.append(mass)
        p,q=polynomials
        for j in range(ceil(a)+3):
            expected=sum(v for (g,k),v in p.items() if g==j)
            assert expected==((1-alpha) if j==floor(a) else alpha if j==floor(a)+1 else 0)
            stats['null_groups']+=int(not expected)
            for k in range(j+3):
                assert q[j,k]==(p[j,j-k] if k<=j else 0)
                stats['joint_coefficients']+=1
        stats['joint_profiles']+=1
    # Basic open-band control for quantifiers.
    for d in range(2,18):
        for j in range(1,d):
            v=Q(j,d)
            assert columns(Q(1),Q(1,2))==(0,)
            assert not rows(Q(0),v,v) and not rows(Q(0),Q(0),1-v)
            stats['varying_exception']+=1
    assert not rows(0,0,1) and not rows(0,0,Q(1,2)) and not rows(0,Q(1,2),Q(1,2))
    assert all(not rows(0,v,h) for h in [Q(-1),Q(0),Q(1,2),Q(1)] for v in (0,h))
    v,h=Q(1,6),Q(1,3)
    assert rows(0,v,h) and not rows(0,(v-h)%1,1-h) and rows(0,(v+h)%1,1-h)
    # A second independent V per column would corrupt the actual count law.
    two=conditional((0,0),h)
    one=conditional((0,),h)
    assert two[2]==h and one[1]**2==Q(1,9)
    # j=0 with k=1 shows why truncated Nat subtraction needs k<=j.
    a=Q(2,3)
    zero_mass=1-a
    assert not columns(a,Q(3,4)) and zero_mass==Q(1,3)
    assert stats['wrong_sign_failures'] and stats['negative_row_cells'] and stats['simultaneous_boundary']
    return dict(status='PASS',scope='finite exact arithmetic, not an a.e. proof',counts=dict(stats),
                controls=dict(wrong_sign={'U':'1/2','V':'1/6','h':'1/3','width':1,'flat_profile':0,'correct_sum':1,'wrong_sum':2},
                redrawn_V={'width':2,'h':'1/3','shared_two_hits':str(two[2]),'independent_two_hits':str(one[1]**2)},
                no_k_le_j={'width':'2/3','j':0,'k':1,'left':0,'wrong_right':str(zero_mass)}))

if __name__=='__main__':
    print(json.dumps(test(),sort_keys=True,indent=2))
