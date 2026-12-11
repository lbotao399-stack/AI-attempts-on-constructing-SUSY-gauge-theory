"""Exact finite source pins, simplex telescoping, orbit and scale checks, not Wilson sampling."""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from math import factorial
import sys

pins = {
    "hodge139.md": "7951a9720f66e1c92a2437038609ba90fe35262b",
    "hodge140.md": "14ef665f9fa9043de0063f0fdf6adea6184abf99",
    "hodge141.md": "eea11f616385cf6e5717621754a39960232c3547",
    "hodge_split141.md": "e2508aa9cb796b5814513d84c1e1ade6c1736f31",
    "hodge_static142.md": "8c3c379bef44cd5e3f5e801d45583a260f5b7e80",
    "hessian_curl146.md": "412644792fbfac8be6261f400ff0116c4184d62a",
    "midpoint_relative148.md": "0775a49c01465aaeb18f6f1b371a4dbe6b7575a4",
    "midpoint_ref148.md": "0bc046de364d4b523957a80ba16fb23734c48352",
    "gaussian_collar148.md": "9c859dbee6f338735f2a1e39ae376b41abf2e76a",
    "actual_sobolev_r96_review.md": "2bd23678a515f096c9ea632c9e8154470646583c",
}
root = Path(__file__).resolve().parent.parent
roots = [Path(sys.argv[1])] if len(sys.argv) > 1 else [
    root / "r148_input/n1/research/november_d06_rotation_recovery_20261203",
    root / "r148_packet"
]
for name, expected in pins.items():
    candidates = [p / name for p in roots if (p / name).exists()]
    assert candidates, name
    raw = candidates[0].read_bytes()
    assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == expected, name

def prim(d,x):
    return d*(x**3/3+d*x*x/2)

n_poly = 0
for a,d,c in product(range(-4,5), repeat=3):
    a,d,c = Q(a,2),Q(d),Q(c,2)
    assert (prim(d,a+c/2)-prim(d,a-c/2))/4-d*c**3/48==d*c*a*(a+d)/4
    e,f = a+c/2+d, a-c/2
    assert (prim(d,e-d)-prim(d,f))/4 == d**4/24-d*d*(e*e+f*f)/8+d*(e**3-f**3)/12
    n_poly += 2

def add(A,B):
    return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(s,A):
    return tuple(tuple(s*x for x in a) for a in A)
def mul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def powm(A,n):
    C=tuple(tuple(Q(i==j) for j in range(3)) for i in range(3))
    for _ in range(n):
        C=mul(C,A)
    return C
n_matrix = 0
for j in range(-4,5):
    H=((Q(5),Q(j,3),Q(1)),(Q(j,3),Q(4),Q(2-j,4)),(Q(1),Q(2-j,4),Q(7)))
    P=((Q(j),Q(0),Q(0)),(Q(0),Q(1,3),Q(0)),(Q(0),Q(0),Q(-j,2)))
    C=add(mul(P,H),scale(-1,mul(H,P)))
    for d in range(10):
        # Triangle coefficient of T^(d+2): integral p^i q^k/(i!k!) = T^(d+2)/(d+2)!
        tri=scale(Q(0),H)
        for i in range(d+1):
            tri=add(tri,mul(mul(powm(H,i),C),powm(H,d-i)))
        tri=scale(Q((-1)**d,factorial(d+2)),tri)
        axis=scale(Q((-1)**(d+1),factorial(d+2)),add(mul(powm(H,d+1),P),scale(-1,mul(P,powm(H,d+1)))))
        assert tri==axis
        n_matrix+=1

n_orbit=0
for h in product(range(-3,4),repeat=4):
    axis=Q(sum((2*x)**4 for x in h),4)
    diag=Q(sum(sum(s*x for s,x in zip(sign,h))**4 for sign in product((-1,1),repeat=4)),16)
    H4=sum(x**4 for x in h)-Q(sum(x*x for x in h)**2,2)
    assert axis-diag==6*H4
    assert 4*(axis-diag)/24==H4
    n_orbit+=1

n_budget=0
for eta in [Q(k,128) for k in range(1,65)]:
    assert -3-Q(5,32)-Q(42,32)+4+Q(15,32)-3*eta==-3*eta
    assert -6-Q(5,16)-Q(21,32)+6+Q(15,16)-3*eta==-Q(1,32)-3*eta
    for Aexp in [3,4]:
        nr=Q(Aexp+1,6)-eta
        nr6=Q(Aexp+1,8)-eta
        assert 6*nr-Aexp-1==-6*eta
        assert 8*nr6-Aexp-1==-8*eta
        assert Aexp+2-2*nr==Q(2*Aexp+5,3)+2*eta
        assert Aexp+2-2*nr6==Q(3*Aexp+7,4)+2*eta
        n_budget+=4
    for m in [Q(15,16),Q(1,3)]:
        assert 4*(-m/4-eta)+m==-4*eta
        assert 6*(-m/6-eta)+m==-6*eta
        n_budget+=2
    n_budget+=2
assert Q(15,64)-Q(1,12)==Q(29,192)
assert 2*(Q(15,64)-Q(1,12))==Q(29,96)
print(f"PASS {len(pins)} immutable source blobs; {n_poly} exact primitive and endpoint identities; {n_matrix} noncommuting heat-time simplex/axis coefficient identities; {n_orbit} exact signed-orbit/quartic normalizations; {n_budget} rational clock prices.")
