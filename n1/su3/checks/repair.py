"""Finite checks of the shared raw-tree clip and the instruction law."""
from functools import lru_cache
from itertools import product
import numpy as np
from finite import adj, eye, close, su3


@lru_cache(None)
def weight(w, cyc=False):
    if not w:
        return 1
    if any(a == b for a,b in zip(w,w[1:])) or cyc and w[0] == w[-1]:
        return 0
    if cyc and len(w) == 2:
        return 2
    return sum(weight(w[:i]+w[i+1:],cyc) for i in range(len(w)))


def coeff(m,n):
    if min(m,n) == 0:
        return 4+2*(m+n)
    return coeff(m-1,n)+coeff(m,n-1)


for n in range(7):
    for w in product(range(4),repeat=n):
        if w:
            assert sum(weight((b,)+w,True) for b in range(4)) == 6*weight(w)
        for k in range(n+1):
            assert sum(weight(w[:k]+(b,)+w[k:]) for b in range(4)) == (
                coeff(k,n-k)*weight(w[:k])*weight(w[k:]))

dist = np.linalg.norm
d0 = .01
dag = lambda x: x.conj().T


def clip(a,u):
    r = a @ dag(u)
    t = (dist(r-eye(3))/d0)**2
    if t < 1:
        return a
    if t >= 4:
        return u
    x,y = np.exp(-1/(4-t)),np.exp(-1/(t-1))
    z,b = np.linalg.eig(r)
    return b @ np.diag(np.exp(1j*np.angle(z)*x/(x+y))) @ np.linalg.inv(b) @ u


def field(v,h,k,u):
    return dag(h) @ clip(h @ v @ dag(k),u) @ k


Q = np.diag([1j,-1j,1])
assert abs(dist(adj(Q)-eye(8),2)-2)<1e-10
close(field(Q,dag(Q),eye(3),eye(3)),Q)
close(field(eye(3),eye(3),eye(3),eye(3)),eye(3))
for i in range(100):
    h,k,u,r,s,g,f = [su3(1) for _ in range(7)]
    t = (i%5)*.6*d0
    a = np.diag(np.exp(1j*np.array([t,-t,0])/np.sqrt(2))) @ u
    v = dag(h) @ a @ k
    A = field(v,h,k,u)
    close(np.linalg.det(A),1)
    close(A @ dag(A),eye(3))
    assert dist(h @ A @ dag(k)-u) <= 2*d0+1e-10
    close(field(dag(v),k,h,dag(u)),dag(A))
    close(field(g @ v @ dag(f),r @ h @ dag(g),s @ k @ dag(f),
                r @ u @ dag(s)),g @ A @ dag(f))
    close(field(v.conj(),h.conj(),k.conj(),u.conj()),A.conj())
    # The two interior tree frames cancel on the straight 3-step root path.
    left = field(h,eye(3),h,eye(3))
    right = field(dag(k),k,eye(3),eye(3))
    assert dist(left @ A @ right-u) <= 6*d0+1e-10
    # The first two orthonormal rows fix the last row and its phase.
    close(np.cross(A[0],A[1]).conj(),A[2])
print("four-color insertion through 6, independent-frame counterexample, shared clip OK")
