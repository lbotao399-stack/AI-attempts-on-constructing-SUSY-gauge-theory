"""Exact scalar reflection and Schur-deficit tests."""
from itertools import product
import sympy as S

R = S.Rational
n = 0
for h, c, d in product((R(1,8), R(1,30), R(1,2592)),
                       (R(-1), R(-1,2), R(0), R(1,2), R(9,10)),
                       (R(0), R(1,8), R(1,2))):
    q = lambda A: A*A + 1 + d - 2*A*c
    assert q(1+h) - q(1-h) == 4*h*(1-c)
    assert 0 <= (q(1+h)-q(1-h))/q(1-h) <= 2*h/(1-h)
    q0 = lambda h: h*h + 1-c*c+d
    assert q0(h) == q0(-h)
    n += 3

for h, wf, cross in product((R(1,5),R(1,10)),
                             (R(1,4),R(3,2),R(2)),
                             (R(0),R(1,3),R(1,2),R(1))):
    u = S.Matrix([[cross], [cross/2]])
    H = S.diag(wf, wf+1)
    F = H + S.Matrix([[0,cross],[-cross,0]])
    Y = -F.inv()*u
    Q = -h-(u.T*Y)[0]
    A = (Y.T*H*Y)[0]
    assert Q == -h+A
    sq = lambda q: q*q
    v = 2*h
    J = (sq(Q+v)-sq(Q))/sq(Q+v)
    assert J == 2*A*v/sq(Q+v)
    assert 0 <= J <= 1
    assert 1-J == sq(Q)/sq(Q+v)
    assert (J==0) == (cross==0)
    n += 5
print(f"{n} exact flat reflection and Schur deficit checks passed")
