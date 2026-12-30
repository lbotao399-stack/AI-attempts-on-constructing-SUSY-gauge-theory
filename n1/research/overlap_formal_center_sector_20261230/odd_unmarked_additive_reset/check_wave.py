"""Exact wave identity in a paired output space with nonzero rank difference.

This is an algebraic fixture for a charged chart, not a particular gauge field.
All plus/minus columns carry the real-wave convention continued to complex q.
"""
from itertools import combinations
import json
from sympy import I, Matrix, Rational as Q, diag, eye, kronecker_product, zeros, cancel

unit = eye(8)
p = diag(1,1,1,1,0,0,0,0)
rot = eye(4)
rot[1:3,1:3] = Matrix([[3,-4],[4,3]])/5
mix = eye(4)
mix[2:,2:] = Matrix([[5,-12],[12,5]])/13
basis = kronecker_product(rot*mix,eye(2))
assert basis.T*basis == unit
v, w = basis[:,:6],basis[:,6:]
J = Matrix([[0,1],[-1,0]])
y = w*(eye(2).row_join(J).row_join(eye(2)+J)/7)*v.T
h = v*v.T
f = h+y
assert h*f == h and f*h == f and y*y == zeros(8)
assert f[:4,:].rank() < 6 and (y.T*y).trace() != 0


def normed(q):
    shift = p/q+q*(unit-p)
    r = shift-unit
    ell = h*r*f
    s = (unit+ell).inv()
    u = shift*f*s
    assert u*(unit+ell) == shift*f and h*u == h and u*h == u
    assert u-f == (unit-f)*r*f*s
    assert u-f-(unit-f)*r*f == -(unit-f)*r*f*ell*s
    det = (unit+ell).det()
    assert det == (v.T*shift*f*v).det()
    for idx in combinations(range(8),6):
        old = (f*v)[list(idx),:].det()
        new = (u*v)[list(idx),:].det()
        degree = 4+6-2*sum(i < 4 for i in idx)
        assert cancel(old*q**degree-q**4*det*new) == 0
    return r,u,s,cancel(q**4*det)


r,u,s,c = normed(Q(9,8))
t,b,_,_ = normed(Q(7,8))
assert u-b == (unit-b)*(r-t)*f*s
assert u-b != (unit-u)*(r-t)*f*s
# Conjugating one column disagrees with analytic continuation.
q=1+I/32
d=cancel((v.T*(p/q+q*(unit-p))*f*v).det()*q**4)
wrong=cancel((v.T*(p/q+q.conjugate()*(unit-p))*f*v).det()*q**4)
assert d != wrong
a=unit/2-p
l=h*a*f
log1=2+l.trace()
log2=(h*a*a*f-l*l).trace()
assert log1 != 2+l.trace()/2 and log2 != 0
print(json.dumps(dict(rank=6,plus_rank=4,minor_checks=56,ratio=str(c),
                      log_first=str(log1),log_second=str(log2)),
                 sort_keys=True,separators=(",",":")))
