"""Exact checks for Bloch.md. Run python3 -I -B bloch_checks.py.
Requires NumPy, strictly object arrays with Python integer/Fraction entries.
The finite physical example uses integer fixed point, explicit error bounds
and exact fraction-free Hermitian inertia (see the proof in Bloch.md).
"""

from fractions import Fraction as Q
from math import factorial, isqrt
import numpy as np

L = 1 << 140


def eye(n):
    return np.eye(n, dtype=object)


def array(rows):
    return np.array(rows, dtype=object)


X = array([[0, 1], [1, 0]])
Z = array([[1, 0], [0, -1]])
Y_im = array([[0, -1], [1, 0]])
J = [0*eye(3),
     array([[0, 0, 0], [0, 0, -1], [0, 1, 0]]),
     array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]),
     array([[0, -1, 0], [1, 0, 0], [0, 0, 0]])]
kron = np.kron
gam = [(kron(X, X), 0*eye(4)), (0*eye(4), kron(X, Y_im)),
       (kron(X, Z), 0*eye(4)), (kron(Z, eye(2)), 0*eye(4))]


def inertia(r, i):
    """Number of negative eigenvalues by unpivoted Hermitian Bareiss."""
    r, i = r.copy(), i.copy()
    assert (r.T == r).all() and (i.T == -i).all()
    count, last = 0, 1
    for k in range(len(r)):
        d = r[k,k]
        assert d and not i[k,k]
        count += int(d*last < 0)
        for a in range(k+1, len(r)):
            for b in range(a, len(r)):
                nr = d*r[a,b] - (r[a,k]*r[k,b] - i[a,k]*i[k,b])
                ni = d*i[a,b] - (r[a,k]*i[k,b] + i[a,k]*r[k,b])
                vr, tr = divmod(nr, last)
                vi, ti = divmod(ni, last)
                assert not tr and not ti
                r[a,b] = r[b,a] = vr
                i[a,b], i[b,a] = vi, -vi
        last = d
    return count


def origin():
    # epsilon*A0 = 2 atan(1/8), alpha=p=0. Exact signed involutions.
    shifts = []
    for j in J:
        w = (kron(eye(2), 65*eye(3)+2*(j@j)) + 16*kron(X,j)) @ kron(Z,eye(3))
        shifts.append(w)
        assert (w == w.T).all() and (w@w == 65**2 * eye(6)).all()
    assert any((a@b != b@a).any() for a in shifts for b in shifts)
    assert inertia(195*eye(6)-sum(shifts), 0*eye(6)) == 3
    print("origin: noncommuting involutions, 3 negative color/wave slots x 4 spin")


def trig(x):
    # |x| <= 1/256. Consecutive powers in separate sine and cosine series.
    assert abs(x) <= Q(1,256) and L*abs(x)**20 < factorial(20)
    return [int(L*sum((-1)**(j//2)*x**j/factorial(j)
                      for j in range(k,20,2))) for k in (0,1)]


def wilson(sign):
    # N=4, A0=1, beta=8^6, all p_mu=pi/4, alpha_mu=pi/4+1/256.
    c = isqrt(L*L//2)
    a, b = trig(Q(1,256))
    co, si = (c*(a-b))//L, (c*(a+b))//L
    rot = L*eye(3) + (L-co)*(J[3]@J[3]) + si*J[3]
    u, v = trig(Q(1,512))
    ar, ai = 6*L*eye(24), 0*eye(24)
    for j,(g,h) in zip(J,gam):
        mix = kron(eye(2), L*eye(3)+(L-u)*(j@j))+sign*v*kron(X,j)
        t = (c*(mix @ kron(Z, rot)))//(L*L)  # real and imaginary parts equal
        sym, skew = t+t.T, t-t.T
        ar += -kron(eye(4),sym)+kron(g,skew)-kron(h,sym)
        ai += -kron(eye(4),skew)+kron(g,sym)+kron(h,skew)
    return ar//16, ai//16  # A/8


def gram(r,i):
    return r.T@r+i.T@i, r.T@i-i.T@r


def physical():
    r,i = wilson(1)
    # A sign change of epsilon conjugates by Z; entrywise flooring can
    # differ slightly after negation. Check before polar iteration.
    z = kron(eye(4),kron(Z,eye(3)))
    for m,n in zip((r,i), wilson(-1)):
        assert max(abs((z@m@z-n).flat[j]) for j in range(24**2)) <= 4
    assert type(r[0,0]) is int
    err = Q(1,1<<120)
    for _ in range(14):
        g, h = gram(r,i)
        r,i = ((3*L**2*r-r@g+i@h)//(2*L**2),
               (3*L**2*i-r@h-i@g)//(2*L**2))
        err = 8*err+Q(48,L)
        assert err < Q(1,1<<65)
    # Half overlap approximant is ((L I+r)+i*i)/(2L).
    g,h = gram(L*eye(24)+r,i)
    bounds = [Q(255,65536), Q(257,65536), Q(1,3)]
    counts = []
    for b in bounds:
        a,d = b.numerator,b.denominator
        counts.append(inertia(d*d*g-(2*L*a)**2*eye(24), d*d*h))
    assert counts == [0,4,4], counts
    print("N=4 A0=1 beta=8^6: certified counts at 255/65536, 257/65536, 1/3:", counts)
    print("Conjugate orbit doubles four complex soft slots to eight.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    origin()
    physical()
