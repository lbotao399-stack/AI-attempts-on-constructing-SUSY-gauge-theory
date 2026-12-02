#!/usr/bin/env python3
"""Exact rational controls for the two-step common collar (not a Haar simulation)."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
import sys

LAMBDA = F(1, 419904)
G = F(1, 1296)
GAMMA = F(3, 839809)

def check_completed_form():
    count = 0
    for m, q, r, u, w in product(
        (-LAMBDA/2, -LAMBDA/4, F(0), LAMBDA/2),
        (F(0), F(1, 3), F(2, 3), F(1)),
        (F(0), F(1, 3), F(2, 3), F(1)),
        (F(-5, 3), F(-1, 7), F(0), F(1, 2), F(3, 2)),
        (F(-2), F(-1, 3), F(0), F(1, 5), F(7, 4)),
    ):
        # The abstract scalar comparison saturates the linked variance.
        # v=√3 w avoids irrational arithmetic in the joint quadratic form.
        a = LAMBDA * (1 - (r*q)**2)
        d = m + LAMBDA
        A = m + a + q*q
        h = F(1, 2)
        E = 3 + h*r*r
        exact = A*u*u - 6*q*u*w + 3*E*w*w
        reverse_schur = m + a + h*(q*r)**2/E
        assert exact == reverse_schur*u*u + 3*E*(w-q*u/E)**2
        assert reverse_schur >= d
        assert exact >= F(3)*d/(1+d) * (3*w*w)
        if A > 0:
            second = E - 3*q*q/A
            assert second >= F(3)*d/(1+d)
        count += 1
    assert F(1, 2)/(3+F(1, 2)) == F(1, 7)
    assert F(3)*(LAMBDA/2)/(1+LAMBDA/2) == GAMMA
    assert int(2*9**4*(9-1)*2) == 209952
    assert F(1, 2*3**4*(3-1)*2) - LAMBDA/2 >= G
    return count

def matmul(a,b):
    return tuple(tuple(sum(i*j for i,j in zip(row,col)) for col in zip(*b)) for row in a)

def apply(a,v):
    return tuple(sum(x*y for x,y in zip(row, v)) for row in a)

def tr(a):
    return tuple(zip(*a))

def plus(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))

def check_flat_killer():
    # The perpendicular two-plane of the physical adjoint 2π/3 rotation,
    # expressed in a non-orthonormal basis with the positive Gram matrix H.
    I = ((1,0),(0,1))
    R = ((0,-1),(1,-1))
    H = ((2,-1),(-1,2))
    R2 = matmul(R,R)
    assert matmul(R,R2) == I
    assert matmul(matmul(tr(R),H),R) == H
    assert plus(I,plus(R,R2)) == ((0,0),(0,0))
    rot = {-1:R2, 0:I, 1:R}
    for v in ((1,0),(0,1),(2,3)):
        out = [F(0),F(0)]
        for xyzt in product((-1,0,1),repeat=4):
            q = apply(rot[xyzt[1]],v)
            out = [old+F(a,9) for old,a in zip(out,q)]
        assert out == [0,0]
    # The positive first pivot holds throughout the strip, but the true
    # second pivot has bare sign on the killed, AP-cancelled sector.
    for m in (-LAMBDA/2, -LAMBDA/8, F(0), LAMBDA/2):
        assert 3-3/(1+m) == (3*m)/(1+m)
        assert (3-3/(1+m) > 0) == (m > 0)
        assert (3-3/(1+m) < 0) == (m < 0)
    return 7

def canonical_edge(x,y):
    return (x,y) if x<y else (y,x)

def route(z,order):
    x = [0]*4
    for axis in order:
        old = tuple(x)
        x[axis] = z[axis]
        new = tuple(x)
        yield canonical_edge(old,new), (1 if old < new else -1)

def norm2(v):
    return sum(a*a for a in v)

def check_local_path_average():
    endpoints = tuple(product((-1,0,1),repeat=4))
    paths = {
        z: tuple(tuple(route(z,o)) for o in permutations([i for i,q in enumerate(z) if q]))
        for z in endpoints
    }
    all_edges = tuple(sorted({e for p in paths.values() for r in p for e,_ in r}))
    assert len(all_edges) == 216
    H = ((F(3,5),F(-4,5)),(F(4,5),F(3,5)))
    assert matmul(tr(H),H) == ((1,0),(0,1))
    D = F(4,5)/len(all_edges)  # one defect edge drawn uniformly per history
    count = 0
    for j in range(1,6):
        vv = {z:(F((sum((i+2)*x for i,x in enumerate(z))+9*j)%13,5),
                 F((sum((i+3)*x*x for i,x in enumerate(z))+j)%11,7))
              for z in endpoints}
        diff2 = F(0)
        for defect in all_edges:
            val = [F(0),F(0)]
            for z,pp in paths.items():
                for p in pp:
                    use = next((sign for e,sign in p if e==defect),0)
                    if not use:
                        continue
                    u = apply(H if use==1 else tr(H), vv[z])
                    for d in range(2):
                        val[d] += (u[d]-vv[z][d])/len(pp)/9
            diff2 += norm2(val)/len(all_edges)
        rhs = 16 * D * sum(norm2(v) for v in vv.values())
        assert diff2 <= rhs
        assert D < F(4,5)  # expectation of sup defect is 4/5
        count += len(all_edges)
    return count

def check_body_and_constants():
    count = 0
    # Good bad histories; worst permitted p2=-b on bad.
    for a,b,p in product((F(1,99),F(1,19),F(1,4),F(1)),
                         (F(1),F(2),F(9)), (F(0),F(1,4),F(1,2),F(1))):
        bad=p*a/(2*(a+b))
        assert (1-bad)*a-bad*b >= a/2
        count += 1
    means = (F(-1+10,2), F(10-1,2))
    assert min(means)>0 and means[0]*means[1]>0
    assert F(-1*10+10*(-1),2) == -10  # Pf expectation does not follow from mean gap
    count += 1
    assert 4*2*3**3 == 216 and sum(comb(4,k)*2**k for k in range(5)) == 81
    for n in (18,36,72,144):
        P0,E0,E1,E2=6*n**4,4*n**4,4*(n//3)**4,4*(n//9)**4
        kp,cpr=F(7,4),F(27)
        Keta=F(3,2)*kp*E1
        Kr=8*P0+kp/2*E1*(27+24*cpr)
        Keta_out=F(3,2)*kp*E2
        Kr_out=8*P0+kp/2*(E1*(3+27+24*cpr)+E2*(27+24*cpr))
        assert Keta/n**4 == F(3,2)*kp*4/81
        assert Kr/n**4 == 48+(kp/2)*F(4,81)*(27+24*cpr)
        assert Keta_out/n**4 == F(3,2)*kp*F(4,6561)
        assert Kr_out/n**4 == 48+(kp/2)*(F(4,81)*(30+24*cpr)+F(4,6561)*(27+24*cpr))
        assert (E0+E1)/F(n**4) == F(328,81)
        count += 1
    return count

if __name__ == "__main__":
    assert sys.flags.optimize == 0
    print("linked completed quadratic fixtures:",check_completed_form())
    print("AP/rotation and bare response fixtures:",check_flat_killer())
    print("local path-weighted fixtures:",check_local_path_average())
    print("signed-body and volume fixtures:",check_body_and_constants())
    print("PASS (exact rational controls, not a physical Ward or Haar simulation)")
