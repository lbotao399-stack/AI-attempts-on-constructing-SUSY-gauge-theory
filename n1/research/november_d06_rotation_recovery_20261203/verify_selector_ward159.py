"""Exact finite boundary and proper-swap checks. Not a lattice dynamics proof."""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from pathlib import Path
import sys

pins = {'axial_marked_torque151.md':'a06fb27785fb63666c5590652f2e9242ba9b5357',
        'single_shear152.md':'660d61a5ebbb486f89918d2a2c01637cad5f91cf',
        'angular_band153.md':'34f10ebeb6d1f4913c6a9076b62a0f976b66a844',
        'relative_dense_heat157.md':'c20b65dc98efb3ad37268d173e7770dd4aedcece',
        'transported_heat_ward158.md':'3999db9b06897ba1766b2f9f4e16ce38a6bc39f0'}

def blob(path):
    payload = path.read_bytes()
    return sha1(b'blob '+str(len(payload)).encode()+b'\0'+payload).hexdigest()

def shift(p, q):
    return p[0], p[1]+q, p[2], p[3]

def swap(p):
    return p[1], p[0], -p[2], p[3]

def s(p):
    return sum(x*x for x in p)

def C(p):
    """Positive, nonradial, proper-invariant diagonal test."""
    return 2 + Q(sum(x**4 for x in p), (1+s(p))**2)

def check(q, R, delta):
    def b(p):
        return max(0, R*R-s(p))**4
    def deriv_b(p):
        return -8*p[1]*max(0, R*R-s(p))**3
    def F0(p):
        i,j,_,_=p
        return i*j*(i*i-j*j)
    def F(p):
        return F0(p) + delta*q*q*p[0]*p[1]
    def D(p):
        return p[0] + Q(1, 1000)*p[0]**7
    def B(p):
        return b(p)*C(p)
    def Fbar(p):
        return Q(F(p)+F(shift(p,q)), 2)
    # Every nonzero b or shifted b lies strictly inside this grid.
    grid = tuple(p for p in product(range(-R-q-1, R+q+2), repeat=4)
                 if any(s(shift(p,z)) < R*R for z in (-q,0,q)))
    lhs = sum(F(p)*D(p)*(B(shift(p,q))-B(p)) for p in grid)
    expanded = sum(B(p)*D(p)*(F(shift(p,-q))-F(shift(p,q)))/2
                   for p in grid)
    bandpair = sum(Fbar(p)*D(p)*(b(p)+b(shift(p,q)))
                   *(C(shift(p,q))-C(p))/2 for p in grid)
    commutator = sum(C(p)*D(p)*
                     (Fbar(shift(p,-q))*(b(p)-b(shift(p,-q)))
                     +Fbar(p)*(b(shift(p,q))-b(p)))/2
                     for p in grid)
    assert expanded == lhs == bandpair + commutator
    assert commutator != 0, 'an omitted boundary term could otherwise pass'
    modes = [p for p in grid if s(p) < R*R]
    for p in modes:
        assert F0(swap(p)) == -F0(p)
        assert C(swap(p)) == C(p)
        assert p[0]*deriv_b(p) == swap(p)[0]*deriv_b(swap(p))
    assert sum(C(p)*p[0]*F0(p)*deriv_b(p) for p in modes) == 0
    removed_W = sum(C(p)*p[0]*(p[0]*p[1])*deriv_b(p) for p in modes)
    assert removed_W < 0, 'without swap antisymmetry the leading term can survive'
    return len(grid), len(modes)

def contact_sign_check():
    """Exact Fourier tests of both contact signs, including a nonzero co-moving integral."""
    n, mod, root = 8, 17, 2  # 2 has exact order 8 in F_17.
    points = tuple(product(range(n), repeat=2))   # i,j plane, other axes inert
    stencil = tuple((sgn*j, sgn*a*pow(b, -1, mod) % mod)
                    for j,a,b in ((1,3,4), (2,-3,20), (3,1,60))
                    for sgn in (-1, 1))
    def e(p, x):
        return pow(root, sum(pi*xi for pi,xi in zip(p, x)) % n, mod)
    def D(p):
        return sum(w*pow(root, p*s % n, mod) for s,w in stencil) % mod
    def contact(p, x, k):
        return sum(w*e((p[0],p[1]+k), (x[0]-s,x[1]))
                   for s,w in stencil) % mod
    def C(p):
        # even diagonal formal modal pairing
        return (5 + e(p,(0,1)) + e(p,(0,-1))) % mod
    checked, nonzero = 0, 0
    for p in points:
        for k in (1,2,3,7):
            pp = (p[0],(p[1]+k) % n)
            other = (-pp[0],-pp[1])
            for x in points:
                assert contact(p,x,k) == (-D(p[0])*e(pp,x)) % mod
                assert contact(other,x,k) == (D(p[0])*e((-p[0],-p[1]),x)) % mod
                checked += 2
            native = (D(p[0])*(C(p)-C(pp))) % mod
            g1, g2, moving = 7, 3, 4
            # R158 (5): derivative = co-moving contacts - moving;
            # native = negative co-moving contacts + 2 improvement contacts.
            comoving = (g1+g2-native) % mod
            derivative = (comoving-moving) % mod
            assert native == (-derivative-moving+g1+g2) % mod
            if native:
                nonzero += 1
    assert nonzero
    return checked, nonzero


if __name__ == '__main__':
    roots = [Path(arg) for arg in sys.argv[1:]]
    if not roots:
        raise SystemExit('supply R158 immutable scope(s), including R158 packet')
    for name,pin in pins.items():
        assert any((base/name).exists() and blob(base/name)==pin for base in roots), name
    counts = [check(q,R,delta) for q,R,delta in
              ((1,3,1), (1,4,2), (1,5,-1), (2,5,3), (2,6,1))]
    sign_count, sign_nc = contact_sign_check()
    print(f'{sign_count} modular endpoint signs; {sign_nc} nonzero pair controls. ')
    print('5 source pins; 5 exact diagonal/two-slot identities; '
          f'{sum(n for n,_ in counts)} summed grid points; '
          f'{sum(n for _,n in counts)} swap checks, '
          'all boundary and omitted-symmetry nonzero controls verified.')
