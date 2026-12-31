#!/usr/bin/env python3
"""Exact continuum mass-shell polynomial Gram of old Maxwell+Majorana
wave amplitudes in ambient projected color-independent spaces."""
import sympy as s
I=s.I
p=s.Matrix(s.symbols('p1:4',real=True)); w=s.Symbol('w',real=True,nonzero=True)
P=s.eye(3)-p*p.T/w**2
shell=w*w-sum(t*t for t in p)
def zok(e):
 num=s.together(s.expand(e)).as_numer_denom()[0]
 return s.rem(s.Poly(num,w,*p),s.Poly(shell,w,*p)).as_expr()==0
def zm(M):return all(zok(e) for e in M)
assert zm(P.H-P) and zm(P*P-P) and zok(P.trace()-2)
# ket phases e^{ipx}, reflected kernel Fourier in bra-ket r uses e^{-ipr}
k=[I*t for t in p]+[-w]; d=[-I*t for t in p]+[w]
E=[s.eye(3)[:,i] for i in range(3)]+[s.zeros(3,1)]
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
U=[k[i]*P*E[j]-k[j]*P*E[i] for i,j in pairs]
for a,(i,j) in enumerate(pairs):
 for b,(l,m) in enumerate(pairs):
  ref=(-1 if 3 in (i,j) else 1)
  delta=lambda a,b:int(a==b)
  expected=-ref*(delta(j,m)*d[i]*d[l]-delta(j,l)*d[i]*d[m]-delta(i,m)*d[j]*d[l]+delta(i,l)*d[j]*d[m])
  assert zok((U[a].H*U[b])[0]-expected),(i,j,l,m)
# actual old Majorana frame
g=[s.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
eps=s.Matrix([[0,1],[-1,0]]);C=s.diag(-eps,eps);E4=s.eye(4)
gp=sum((a*b for a,b in zip(p,g[:3])),s.zeros(4))
PS=(E4-I*C*g[3]*gp*C.inv()/w)/2
D=-w*g[3]+I*gp
assert zm(PS.H-PS) and zm(PS*PS-PS) and zok(PS.trace()-2)
assert zm(D*PS.T)
assert zm(2*PS.H*PS-(E4-I*C*g[3]*gp*C.inv()/w))
print('PASS exact on-shell polynomial: all 36 reflected Maxwell curvature Gram entries (common factor 2/w), transverse rank2 projector; Majorana rank2 Gram (factor2) and ket Dirac D PSᵀ=0.')
