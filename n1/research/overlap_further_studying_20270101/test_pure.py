"""Small rational tests of the singleton projector and pure chiral graph count."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

import quantum_q as Q


def casimir():
    # Use tr(XY) and the dual basis for the second action.
    for a in Q.COLORS:
        out = Counter()
        for i,(j,c) in Q.DUAL.items():
            if (j,a) in Q.BR:
                k,d = Q.BR[j,a]
                if (i,k) in Q.BR:
                    b,e = Q.BR[i,k]
                    out[b] += c*d*e
        assert out=={a:4}
    return 4


def weight(z,other,x):
    # x has two entries per distinguished site. Work on a fixed linear chart.
    value = F(1)
    for i,u in enumerate(z):
        for y in x[2*i:2*i+2]:
            for j,v in enumerate(z+other):
                if i!=j:
                    value *= F(y-v,u-v)
                    if not value:
                        return value
    for i,j in combinations(range(len(z)),2):
        for u,v in product(x[2*i:2*i+2],x[2*j:2*j+2]):
            value *= F(u-v,z[i]-z[j])
    return value


def projector():
    assert casimir()==4
    paired = (7,7,9,10)
    for n in range(1,5):
        z = tuple(range(1,n+1))
        original = tuple(v for u in z for v in (u,u))
        assert weight(z,paired,original)==1
        for k in range(2*n):
            for a in paired:
                assert not weight(z,paired,original[:k]+(a,)+original[k+1:])
        # Each derivative hits one of the cochain arguments.
        # With n arguments, survivors must be permutations of complete pairs.
        args = tuple(11+3*i for i in range(n))
        if n<=3:
            for length in (n-1,n):
                survivors = set()
                for assignment in product(range(length),repeat=2*n):
                    images = tuple(args[k] for k in assignment)
                    if weight(z,paired,images):
                        survivors.add(assignment)
                expected = {tuple(a for i in perm for a in (i,i))
                            for perm in permutations(range(n))} if length==n else set()
                assert survivors==expected
        # In the distinct-position fibre only one assignment survives.
        for values in permutations(z):
            total = sum(weight(z,paired,tuple(values[i] for i in perm for _ in range(2)))
                        for perm in permutations(range(n)))
            assert total==1
    print("trace Casimir 4, separated allocations through 3, fibre identity through 4 PASS")


def forests():
    # Connected components of a binary graph on t trivalent interactions,
    # where the first insertion is pure ghost. Count physical edges only.
    for t in range(1,21):
        possible = set()
        for internal in range(t-1,t+1):
            for left in range(2*t+1):
                right = 2*t-internal-left
                if min(left,right)<1 or max(left,right)+internal>2*t-1:
                    continue
                # Internal edges consume one interaction b each. A left
                # spoke does too. Allow even fields at the root or ghost.
                for root_b in range(right+1):
                    used_b = internal+left+right-root_b
                    used_c = internal+root_b
                    if used_b<=t and used_c<=2*t:
                        possible.add((internal,left,right,root_b,t-used_b,2*t-used_c))
        assert possible=={(t-1,1,t,t,0,1)}
    print("pure left input, connected component counts through 20 PASS")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    projector()
    forests()
