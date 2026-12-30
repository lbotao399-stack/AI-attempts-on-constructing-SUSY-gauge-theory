#!/usr/bin/env python3
"""Finite symbolic geometry and dimension factors; no gauge expectation or RG limit."""
from itertools import product
import sympy as s
for N in range(1,6):
    fine=2*N
    used=set()
    for x in product(range(N), repeat=4):
        y=tuple(2*a+1 for a in x)
        for d in range(4):
            ym=tuple((q+(i==d))%fine for i,q in enumerate(y))
            yend=tuple((q+(i==d))%fine for i,q in enumerate(ym))
            nx=tuple((q+(i==d))%N for i,q in enumerate(x))
            assert yend==tuple(2*a+1 for a in nx)
            assert (y,d) not in used and (ym,d) not in used and y!=ym
            used.update(((y,d),(ym,d)))
    assert len(used)==8*N**4
    assert len(used)<4*fine**4
# Gauge marginal coarse plaquette is product of four fine plaquettes conjugated to corner.
# Label 2x2 square: horizontal h_xy, x∈{0,1}, y∈{0,1,2}; vertical v_xy, x∈{0,1,2}, y∈{0,1}.
h={(x,y):f'h{x}{y}' for x in range(2) for y in range(3)}
v={(x,y):f'v{x}{y}' for x in range(3) for y in range(2)}
def word(*xs):
    out=[]
    for x in xs:
        if out and out[-1]==(x[0],-x[1]):out.pop()
        else:out.append(x)
    return tuple(out)
def mult(*xs):return word(*(x for v in xs for x in v))
def pos(x):return ((x,1),)
def inv(xs):return tuple((x,-p) for x,p in reversed(xs))
def plaq(x,y):return mult(pos(h[x,y]),pos(v[x+1,y]),inv(pos(h[x,y+1])),inv(pos(v[x,y])))
# First combine horizontally along each row. Shared interior v cancels.
def row(y):
    r=pos(h[0,y])
    return mult(r,plaq(1,y),inv(r),plaq(0,y))
# Then combine upper row transported by the two left vertical edges? Upper 2x1 row begins at (0,1),
# transport by v00 only, then multiply lower row so the internal horizontal edge pair cancels.
coarse=mult(pos(h[0,0]),pos(h[1,0]),pos(v[2,0]),pos(v[2,1]),
            inv(pos(h[1,2])),inv(pos(h[0,2])),inv(pos(v[0,1])),inv(pos(v[0,0])))
# Combining lower row then translated upper row needs cancellation at shared horizontal link.
# choose upper row transported along lower row right-side interface path from base: horizontal bottom plus right vertical.
p=mult(pos(h[0,0]),pos(h[1,0]),pos(v[2,0])) # base to (2,1)
upper_lr=mult(inv(pos(h[1,1])),inv(pos(h[0,1]))) # (2,1) to (0,1)
trans=mult(p,upper_lr)
assert mult(trans,row(1),inv(trans),row(0))==coarse
# All four leaf color components use Tr sigma U/(2i)=u_a, T_a=-i sigma/2.
i=s.I; x=s.symbols('u0:4', real=True); pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-i],[i,0]]),s.diag(1,-1)]; I=s.eye(2)
U=x[0]*I+i*sum((x[k+1]*pauli[k] for k in range(3)),s.zeros(2))
Uinv=x[0]*I-i*sum((x[k+1]*pauli[k] for k in range(3)),s.zeros(2)) # exact SU2 adjoint inverse on unit sphere
for k in range(3):assert s.expand(s.trace(pauli[k]*U)/(2*i))==x[k+1]
T=[-i*p/2 for p in pauli]
assert s.simplify((U-Uinv)/8-sum((-x[k+1]*T[k]/2 for k in range(3)),s.zeros(2)))==s.zeros(2)
print('PASS exact disjoint fine-edge paths, 2x2 plaquette noncommuting decomposition, curvature color factors')
