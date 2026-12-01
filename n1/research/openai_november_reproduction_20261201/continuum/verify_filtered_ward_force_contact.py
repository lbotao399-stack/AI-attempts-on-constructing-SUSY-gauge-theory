#!/usr/bin/env python3
"""Exact replay: 4-cycle spatial slice, adjoint-color transport, no float."""
import sympy as S

n, q = 4, 3
I = S.I
Z = S.zeros
A = S.Matrix([[0,-1,0],[1,0,0],[0,0,0]])
R = S.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
count = 0
def check(x, y):
    global count
    assert x == y, (x, y)
    count += 1

def B(x, R):
    b = Z(q, n*q)
    y = (x+1) % n
    b[:,x*q:(x+1)*q] = -S.eye(q)
    b[:,y*q:(y+1)*q] = R
    return b

def stencil(links, marks):
    ell = Z(n*q)
    dl = Z(n*q)
    for x, (R, A) in enumerate(zip(links, marks)):
        b = B(x, R)
        y = (x+1) % n
        db = Z(q, n*q)
        db[:,y*q:(y+1)*q] = A*R
        ell += b.T*b/2
        dl += (db.T*b+b.T*db)/2
        u = Z(q,n*q)
        u[:,x*q:(x+1)*q] = S.eye(q)
        check((db.T*b+b.T*db)/2, (-u.T*A*b+b.T*A*u)/2)
    return ell, dl

def df(L, d):
    return sum((c*L**r*d*L**(j-1-r)
                for j,c in [(2,1),(3,2),(4,-1)] for r in range(j)), Z(n*q))
def f(L):
    return L**2+2*L**3-L**4

for links in ([S.eye(q)]*n,[R, R.T, R, S.eye(q)]):
    theta = [A,-A,2*A,Z(q)]
    marks = [theta[x]-links[x]*theta[(x+1)%n]*links[x].T for x in range(n)]
    L, d = stencil(links, marks)
    D = S.diag(*theta)
    check(d, D*L-L*D)
    check(df(L,d), D*f(L)-f(L)*D)

for j in (1,2,3):
    phase = I**j
    xspec = 1-(phase+phase.conjugate())/2
    c, d = S.eye(q)[:,0], S.eye(q)[:,1]
    u = S.Matrix.vstack(*([c/2]*n))
    v = S.Matrix.vstack(*[phase**x*d/2 for x in range(n)])
    L, dl = stencil([S.eye(q)]*n,[A]+[Z(q)]*(n-1))
    check(L*u, Z(n*q,1))
    check(L*v, xspec*v)
    nonzero = S.simplify(-(phase-1)*(c.T*A*d)[0]/(2*n)*f(xspec)/xspec)
    check(S.simplify((u.conjugate().T*df(L,dl)*v)[0]), nonzero)
    check(nonzero == 0, False)
    L2, d2 = stencil([S.eye(q)]*n,[phase**(-x)*A for x in range(n)])
    check(L2,L)
    check(S.simplify((u.conjugate().T*df(L2,d2)*v)[0]), n*nonzero)
print(f"{count} exact filtered-Ward force contact checks passed")
