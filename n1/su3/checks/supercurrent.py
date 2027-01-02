"""Signed rotation multiplicities in all three odd Z6 channels."""
from itertools import permutations, product
import numpy as np
from finite import chir, gamma, eye, close

P = {s:(eye(4)+s*chir)/2 for s in (-1,1)}


def lift(A):
    # Reduce the orthogonal matrix using coordinate-aligned Householder steps.
    B = A.copy()
    R = eye(4)
    for j in range(4):
        v = B[:,j]-eye(4)[:,j]
        r = np.linalg.norm(v)
        if r < 1.e-10:
            continue
        v /= r
        B = (eye(4)-2*np.outer(v,v))@B
        R = (1j*chir @ sum(a*g for a,g in zip(v,gamma))) @ R
    close(B,eye(4))
    U = R.conj().T
    for j,g in enumerate(gamma):
        close(U@g@R,sum(a*f for a,f in zip(A[:,j],gamma)))
    return U


def character(A,proj=None):
    if proj is None:
        proj = eye(len(A))
    return tuple(np.trace(proj @ np.linalg.matrix_power(A,i)) for i in (1,2,3))


def second(ch,s):
    a,b,_ = ch
    return (a*a+s*b)/2


def third(ch,s):
    a,b,c = ch
    return (a**3+3*s*a*b+2*c)/6


total = {q:np.zeros(6,complex) for q in (1,-1,3)}
count = 0
for pi in permutations(range(4)):
    for signs in product((1,-1),repeat=4):
        A = eye(4)[:,pi]*signs
        if np.linalg.det(A)<0:
            continue
        U = lift(A)
        close(U@chir,chir@U)
        count += 1
        chi = character(A)
        f = second(chi,-1)
        F = chi[0]*f
        h = {s:character(U,P[s]) for s in P}
        bra = h[1][0].conjugate()
        for s in P:
            t = bra*h[s][0]
            total[s][:4] += t*np.array([f,F,F,F-third(chi,-1)])
            for col,sym in enumerate((1,-1),4):
                total[s][col] += bra*second(h[s],sym)*h[-s][0]
                total[3][col] += bra*third(h[s],sym)
assert count == 192
# GX, derivative profile, F dX, (dF) X, f XXX, d XXX
for q,want in ((1,[1,0,0,0,0,0]),(-1,[0,2,2,1,0,1]),(3,[0]*6)):
    close(total[q]/count,want)
print("192 proper rotations and the three odd octet residues, including both cubics, passed")
