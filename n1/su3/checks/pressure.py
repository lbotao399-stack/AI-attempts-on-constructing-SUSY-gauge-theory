"""Finite checks on the two heights, heat recursion and compressed inverse."""
from fractions import Fraction as F
import numpy as np
from finite import close, eye, col, su3, adj

eps = F(1,10**8)
l = F(2,3) + eps
loss = 12000 * (l * F(3,2) - 1)
assert loss == F(9,50000)
assert loss+max(l*(F(3,2)-F(1,25))-1, l*(3-F(1,25))-2) < -F(1,50)
assert loss+max(12*(l-1), l*(8-F(333,25))) < -F(7,2)
assert loss-2 < -F(199,100)
assert 1+3*l == 3+3*eps < F(76,25)
assert 2+F(1,25)+F(13,16) < F(29,10)
assert -F(199,100) + F(23,16) < -F(1,2)
assert -F(7,4) + F(7,16) == -F(21,16)

basis = np.sqrt(2)*1j*col
close(-np.einsum("aij,bji->ab",basis,basis),eye(8))
for h in (su3(1),su3(.1)):
    close(adj(h) @ adj(h).T, eye(8))
    close(h @ basis @ h.conj().T, np.einsum('ba,bij->aij',adj(h),basis))
    close(h @ np.sum(basis @ basis,axis=0) @ h.conj().T,-8/3*eye(3))
x = np.geomspace(1e-10,1e5,301)
z = 1/(1+x)
phi = -np.log1p(-z**3)
assert np.min(-np.log1p(-z)-z-z*z/2-phi/3) >= -1e-12

rng = np.random.default_rng(337)
a = rng.normal(size=(32,32)) / 8
a += a.T.copy()
q = a @ a + eye(32)*.01
i = np.arange(13)
m = q[np.ix_(i,i)]
def test(matrix):
    d, v = np.linalg.eigh(matrix)
    return (v * -np.log1p(-(1+d)**-3)) @ v.T
assert np.trace(test(m)) <= np.trace(test(q)[np.ix_(i,i)]) + 1e-12
s = np.exp(rng.normal(size=13)*.01)
b = m * s[:,None] / s[None,:]
r = np.linalg.inv(b + eye(len(m)))
g = eye(len(m)) - r @ r @ r
close(-np.linalg.slogdet(g)[1], np.trace(test(m)))
close(np.linalg.solve(g,r + r @ r + r @ r @ r), np.linalg.inv(b))
print("heat exponents, all eight metric axes, subtracted scalar and logarithmic split OK")
