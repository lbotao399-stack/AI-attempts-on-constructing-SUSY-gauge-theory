"""Exact primary Clifford/S/Pauli and lower-frame conversion.
Original ForwardCone §3 and checker conventions. No continuum estimate
or interacting physical field construction is tested by this file.
"""
import sympy as s

I=s.I
eps=s.Matrix([[0,1],[-1,0]])
sigma=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
eye=s.eye(2)
gam=[s.kronecker_product(sigma[1],p) for p in sigma]+[s.kronecker_product(sigma[0],eye)]
C0=gam[1]*gam[3]
S0=C0*gam[3]
assert gam[0]*gam[1]*gam[2]*gam[3]==s.diag(1,1,-1,-1)
assert all(g.T==-C0*g*C0.inv() for g in gam)
assert S0*S0.conjugate()==s.eye(4)
assert S0[:2,2:]==-eps
assert C0.inv()[:2,:2]==eps
assert eps*eps== -eye
assert eps*eps.T==eye
lam=s.symbols("lam",nonzero=True)
C=lam*C0
S=C*gam[3]
ts=[(g*C.inv())[:2,2:] for g in gam]
SPM=S[:2,2:]
assert SPM==-lam*eps
assert ts[3]*SPM.T==eye
assert all(s.simplify(I*ts[k]*SPM.T)==sigma[k] for k in range(3))
for k in range(3):
    assert eps*sigma[k].T*eps.T==-sigma[k]
    assert s.simplify(lam*ts[k].T*eps.T)==I*sigma[k]
assert s.simplify(lam*ts[3].T*eps.T)==eye
H,p1,p2,p3=s.symbols('H p1 p2 p3',real=True)
M=H*eye+p1*sigma[0]+p2*sigma[1]+p3*sigma[2]
assert eps*M.T*eps.T==H*eye-p1*sigma[0]-p2*sigma[1]-p3*sigma[2]
# A concrete exact wrong orientation counterexample.
nullM=2*M.subs({H:1,p1:0,p2:0,p3:1})
assert nullM==s.diag(4,0)
assert eps*nullM.T*eps.T==s.diag(0,4)
assert nullM!=eps*nullM.T*eps.T
# Ward coefficient: q1 R0 - q0 R1 from Eq17 current antisym + improvement.
c,r,L=s.symbols("c r L",nonzero=True)
Ranti=2*r*(-1/lam)*L-4*r/3*((-1/lam)-(1/lam))*L
assert s.simplify(Ranti-2*r/(3*lam)*L)==0
assert s.simplify(c*lam*Ranti-(-2*r/(3*lam))*(-c*lam*L))==0
# Inverse frame leaves original selected charge unchanged.
q=s.Matrix(s.symbols("q0 q1"))
b=s.Matrix(s.symbols("b0 b1"))
Qf=eps*b; Bf=eps*q
assert -eps*Bf==q and -eps*Qf==b
print("EXACT primary gamma/S/Pauli, lower translation dual, inverse charge frame, FZ cX, wrong-orientation null counterexample: PASS")
