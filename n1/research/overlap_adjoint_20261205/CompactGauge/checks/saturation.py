"""Six required spin slots and ordered surplus minors, exact left-source signs."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from finite import exterior
from matrix import det, ident, kron, mul, parity, pf, scale, sub, tr


def check(plus,minus):
    k = 2*(plus+minus)
    signs = [-1]*plus+[1]*minus+[-1,1]
    d = len(signs)*2
    C = kron([[x*signs[i] for x in row] for i,row in enumerate(ident(d//2))],
             [[0,1],[-1,0]])
    M = [[x if i>=k else 0 for x in row] for i,row in enumerate(C)]
    # Two surplus rows include an equation row. Mix the kernel columns
    # into nonadjacent positions and retain a last skew contact.
    F = ident(d)[:k+2]
    for i in range(k):
        F[i][(i+1)%k] += 2
        F[i][k+i%2] += i+1
    F[-2][0] = 1
    F[1],F[-1] = F[-1],F[1]
    assert not any(F[1][:k])
    coeff = exterior(M,F)
    paired = mul(F,scale(C,-1),tr(F))
    count = 0
    for b in range(len(F)+1):
        for slots in combinations(range(len(F)),b):
            expected = 0
            if not b%2:
                for L in combinations(slots,k):
                    D = det(sub(F,L,range(k)))
                    if 1 in L:
                        assert D==0
                    if not D:
                        continue
                    tail = tuple(i for i in slots if i not in L)
                    expected += parity(L+tail)*D*pf(sub(paired,tail,tail))
            actual = coeff.get(sum(1<<i for i in slots),0)
            assert actual==pf(C)*(-1)**minus*expected
            if b<k:
                assert actual==0
            count += int(actual!=0)
    assert count>=2
    if plus*minus:
        assert all(det(sub([row[:2*plus]+[0]*(d-2*plus) for row in F],L,range(k)))==0
                   for L in combinations(range(k+2),k))
    return count


if __name__=="__main__":
    counts = [check(*case) for case in ((3,0),(0,3),(1,1),(1,0),(0,1),(2,1))]
    print("PASS signed saturation at plus and minus six, opposite pairs, index two and surplus",counts)
