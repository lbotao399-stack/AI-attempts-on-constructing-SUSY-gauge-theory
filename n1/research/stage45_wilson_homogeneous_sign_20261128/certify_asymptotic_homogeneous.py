"""Exact certificate for a small-curvature homogeneous Wilson Pfaffian sign change.

The symbolic calculation identifies a real quartic root. Finite-field
computations certify nonzero rational functions at that algebraic root.
"""

from fractions import Fraction
from itertools import product

import numpy as np
import sympy as sp

from symbolic_base import K, amplitudes, c, f, p0, rotated_amplitudes, rotation


def polynomial(x):
    return 100000000*x**4 - 252380000*x**2 + 152731961


def check_defining_polynomial():
    assert rotation * rotation.T == sp.eye(4) and rotation.det() == 1
    assert rotation * p0 == sp.Matrix([0, 0, 0, sp.Rational(5, 2)])
    assert rotation * amplitudes == rotated_amplitudes
    target = polynomial(f)
    assert sp.Poly(K.det(method="domain-ge")-target/409600, f).is_zero
    low, high = Fraction("1.23166"), Fraction("1.23167")
    assert polynomial(low) < 0 < polynomial(high)
    assert 400000000*low**2 - 504760000 > 0
    max_links = (Fraction(256, 100), Fraction(3, 5),
                 Fraction(76, 100), Fraction(192, 100))
    for direction, limit in enumerate(max_links):
        row = amplitudes[direction, :].subs({f:high, c:0})
        assert row.dot(row) <= limit**2
    assert sum(max_links) < 6
    assert sum((abs(x) + y)**2 for x, y in zip(p0, max_links)) < 40
    assert amplitudes[1, :].subs(c, 0).cross(amplitudes[2, :].subs(c, 0)) != sp.zeros(1, 3)
    # Reduction modulo the Gaussian prime with i=27 at p=73 gives
    # x^4-20 x²-26. Both quadratic-in-x² discriminant and constant
    # are nonsquares. Any factorization has either zero linear terms
    # or equal constants in its two monic quadratic factors.
    inv_lead = pow(100000000, -1, 73)
    assert (-252380000*inv_lead) % 73 == 53
    assert (152731961*inv_lead) % 73 == 47
    assert sp.isprime(73) and 27**2 % 73 == 72
    assert (53**2 - 4*47) % 73 == 66
    assert pow(66, 36, 73) == pow(47, 36, 73) == 72
    print("Simple real root in (1.23166,1.23167), irreducible over Q(i).")


def cross(v):
    x, y, z = v
    return np.array([[0,-z,y],[z,0,-x],[-y,x,0]], dtype=np.int64)


def turn_mod(q, p):
    q = Fraction(q)
    return q.numerator * pow(q.denominator, -1, p) % p


def context(p, imaginary, root):
    def modular(matrix):
        return np.array([[turn_mod(value, p) for value in row] for row in matrix.tolist()])

    params = modular(amplitudes.subs({f:root, c:0}))
    f_alpha = modular(amplitudes.diff(f))
    c_alpha = modular(amplitudes.diff(c))
    pauli = np.array([[[0, 1], [1, 0]], [[0, -imaginary], [imaginary, 0]], [[1, 0], [0, -1]]])
    return params, f_alpha, c_alpha, pauli


def weyl(h, imaginary, pauli, p):
    return (np.kron(np.eye(2, dtype=np.int64), h[3]) + imaginary *
            sum(np.kron(pauli[i], h[i]) for i in range(3))) % p


def elimination(a, p, inverse=False):
    y = a.copy() % p
    n = y.shape[0]
    if inverse:
        y = np.column_stack((y, np.eye(n, dtype=np.int64)))
    result = 1
    for k in range(n):
        candidates = np.flatnonzero(y[k:, k])
        if not candidates.size:
            if inverse:
                raise ZeroDivisionError("singular modular matrix")
            return 0
        j = k + candidates[0]
        if j != k:
            y[[j,k]] = y[[k,j]]
            result = -result
        pivot = int(y[k,k])
        result = result*pivot % p
        scale = pow(pivot, -1, p)
        if inverse:
            y[k,:] = y[k,:]*scale % p
            for j in range(n):
                if j != k:
                    y[j,:] = (y[j,:]-y[j,k]*y[k,:]) % p
        else:
            y[k+1:,k:] = (y[k+1:,k:] - y[k+1:,k,None]*scale*y[k,None,k:]) % p
    return y[:,n:] if inverse else result % p


class Pair:
    """Values at the two modular embeddings of i, with symbolic conjugation."""

    modulus = 109

    def __init__(self, a, b=None):
        self.a = np.asarray(a, dtype=np.int64) % self.modulus
        self.b = self.a.copy() if b is None else np.asarray(b, dtype=np.int64) % self.modulus

    @classmethod
    def rational(cls, n, d=1):
        return cls(n*pow(d,-1,cls.modulus))

    def __add__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        return Pair(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        return Pair(self.a*other.a, self.b*other.b)

    __rmul__ = __mul__

    def __matmul__(self, other):
        return Pair(self.a @ other.a, self.b @ other.b)

    @property
    def H(self):
        return Pair(self.b.T, self.a.T)

    def inverse(self):
        if self.a.ndim == 0:
            return Pair(pow(int(self.a), -1, self.modulus), pow(int(self.b), -1, self.modulus))
        return Pair(elimination(self.a,self.modulus,True), elimination(self.b,self.modulus,True))

    def take(self, i, j):
        return Pair(self.a[i,j], self.b[i,j])

    def trace(self):
        return Pair(np.trace(self.a), np.trace(self.b))

    def check_equal(self, other):
        assert np.array_equal(self.a,other.a) and np.array_equal(self.b,other.b)


def blocks(a,b,c,d):
    return Pair(np.block([[a.a,b.a],[c.a,d.a]]),np.block([[a.b,b.b],[c.b,d.b]]))


def off(k):
    z=Pair(np.zeros((6,6),dtype=np.int64))
    return blocks(z,k,k.H,z)


def diag(w):
    z=Pair(np.zeros((6,6),dtype=np.int64))
    return blocks(w,z,z,-w)


def spin_scalar(a):
    eye=np.eye(2,dtype=np.int64)
    return Pair(np.kron(eye,a.a),np.kron(eye,a.b))


def adj_column_zero(k):
    def one(q):
        rows=np.arange(1,6)
        return np.array([(-1)**j*elimination(q[np.ix_(rows,[i for i in range(6) if i!=j])],
                                             Pair.modulus) for j in range(6)])[:,None]
    return Pair(one(k.a),one(k.b))


def centered_powers(h, n):
    out=h
    for _ in range(1,n):
        out=[x@y for x,y in zip(out,h)]
    return out


def check_nonzero_splitting():
    p, imaginary, root = 109, 33, 1
    Pair.modulus=p
    assert sp.isprime(p) and imaginary**2 % p == p-1 and polynomial(root) % p == 0
    params, ff, cc, pauli = context(p,imaginary,root)
    id3=np.eye(3,dtype=np.int64)
    id6=Pair(np.eye(6,dtype=np.int64))
    moments=tuple(turn_mod(momentum, p) for momentum in p0)

    def hs(q, v):
        return [Pair(qi*id3+imaginary*cross(vi),qi*id3-imaginary*cross(vi))
                for qi,vi in zip(q,v)]

    def k(h):
        plus=weyl([a.a for a in h],imaginary,pauli,p)
        minus=weyl([a.b for a in h],-imaginary,pauli.conj()*
                          np.array([1,-1,1])[:,None,None],p)
        return Pair(plus,minus)

    h=hs(moments,params)
    hf,hc=hs((0,0,0,0),ff),hs((0,0,0,0),cc)
    k0=k(h)
    assert elimination(k0.a,p)==elimination(k0.b,p)==0
    r=adj_column_zero(k0)
    ell=adj_column_zero(k0.H)
    (k0@r).check_equal(Pair(np.zeros((6,1),dtype=np.int64)))
    (k0.H@ell).check_equal(Pair(np.zeros((6,1),dtype=np.int64)))
    pr=(r@r.H)*(r.H@r).take(0,0).inverse()
    pl=(ell@ell.H)*(ell.H@ell).take(0,0).inverse()
    z=Pair(np.zeros((6,6),dtype=np.int64))
    proj=blocks(pl,z,z,pr)
    l0=off(k0)
    high=(l0+proj).inverse()-proj

    w2=spin_scalar(sum(centered_powers(h,2)))*Pair.rational(1,2)
    tau=(pl@w2).trace()
    tau.check_equal((pr@w2).trace())
    l1=diag(w2-tau*id6)
    l2=off(k(centered_powers(h,3))*Pair.rational(-1,6))
    lf,lc=off(k(hf)),off(k(hc))
    lv=Pair(np.r_[ell.a, np.zeros((6,1),dtype=np.int64)],
            np.r_[ell.b, np.zeros((6,1),dtype=np.int64)])
    rv=Pair(np.r_[np.zeros((6,1),dtype=np.int64),r.a],
            np.r_[np.zeros((6,1),dtype=np.int64),r.b])
    def sandwich(m):
        return (lv.H@m@rv).take(0,0)

    base=sandwich(l2-l1@high@l1)
    vf,vc=sandwich(lf),sandwich(lc)
    half=Pair.rational(1,2)
    imaginary_unit=Pair(imaginary,-imaginary)
    def rp(z):
        return ((z+z.H)*half).a.item()
    def ip(z):
        return ((z-z.H)*half*imaginary_unit.inverse()).a.item()
    a,b,c,d=rp(vf),rp(vc),ip(vf),ip(vc)
    jac=(a*d-b*c)%p
    assert jac
    inv_jac=pow(jac,-1,p)
    f2=Pair((-rp(base)*d+b*ip(base))*inv_jac)
    c2=Pair((-a*ip(base)+c*rp(base))*inv_jac)
    l2=l2+f2*lf+c2*lc
    sandwich(l2-l1@high@l1).check_equal(Pair(0))
    hder=[u*f2+v*c2 for u,v in zip(hf,hc)]
    w4=spin_scalar(sum(centered_powers(h,4)))*Pair.rational(-1,24)
    w_shift=spin_scalar(sum(u@v+v@u for u,v in zip(h,hder)))*half
    l3=diag(w4+w_shift)
    coefficient=(proj@(l3-l2@high@l1-l1@high@l2+l1@high@l1@high@l1)).trace()
    assert coefficient.a.item() == coefficient.b.item() != 0
    print(f"Rank-five Weyl kernel; nonzero off-diagonal Jacobian {jac} and "
          f"cubic reduced trace {coefficient.a.item()} modulo {p}.")


def check_other_momenta():
    candidates = {
        (x,y,z,w) for x,y,z,w in product(range(-6,7), repeat=4)
        if 4*(x*x+y*y+z*z)+(2*w+1)**2 <= 144
        and (x,y,z,w) not in {(2,0,0,1),(-2,0,0,-2)}
    }
    count=len(candidates)
    for p, imaginary, root in [(109,33,1),(113,15,2),(193,81,48),(229,107,11),
                               (241,64,13),(277,60,73),(293,138,41)]:
        assert sp.isprime(p) and imaginary**2 % p == p-1 and polynomial(root)%p==0
        params, _, _, pauli=context(p,imaginary,root)
        gauge=weyl([imaginary*cross(a) for a in params],imaginary,pauli,p)
        id6=np.eye(6,dtype=np.int64)
        linear=[imaginary*np.kron(sigma,np.eye(3,dtype=np.int64)) for sigma in pauli]
        half=pow(2,-1,p)
        left=set()
        for x,y,z,w in candidates:
            k=(gauge+(w+half)*id6+x*linear[0]+y*linear[1]+z*linear[2]) % p
            if not elimination(k,p):
                left.add((x,y,z,w))
        candidates=left
        if not candidates:
            break
    assert not candidates, sorted(candidates)
    print(f"Excluded all {count} other continuum grid momenta with |q|≤6.")


if __name__=="__main__":
    check_defining_polynomial()
    check_nonzero_splitting()
    check_other_momenta()
