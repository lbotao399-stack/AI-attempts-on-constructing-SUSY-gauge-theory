"""Exact replays of cut endpoint gluing and literal boundary collision (theorem is analytic)."""
from pathlib import Path
from runpy import run_path
import sympy as s
from itertools import combinations
src=Path(__file__).with_name("verify_original_graded_clover_reflection.py")
d=run_path(str(src))
T,K,Kf,LS,AS,H=(d[k] for k in ("T","K","Kf","LS","AS","H"))
J,Jr=d["J"],d["Jr"]
R=Kf*H*K+K*H*Kf
assert J==LS.T*R*LS
assert Jr*J==LS.T*R.T*AS*R*LS
assert Jr*J!=LS.T*R.T*AS**2*R*LS
Z=s.trace(T**12)
family=[T**6,J*T**4,T*J*T**3]
Gram=s.Matrix(3,3,lambda i,j:s.trace(family[i].T*family[j])/Z)
assert Gram==Gram.T and Z>0
for k in range(1,4):
    for idx in combinations(range(3),k):
        assert Gram.extract(idx,idx).det()>=0
print("Exact touch fixture: a single shared A, 7 cross/interior Gram minors, double-A fails")

Q=s.Rational
for nt in (10,11):
    for b in (Q(5,3),Q(5,4),Q(2591,2592)):
        nu=Q(nt,2)
        D=b*s.eye(nt)
        for j in range(nt-1):
            D[j,j+1]=-1
        D[-1,0]=1
        Z=D.det()
        g=D.adjugate()[nt//2,nt//2]/Z
        assert g==b**(nt-1)/(1+b**nt)
        G=s.Matrix([[1,-g],[-g,0]])
        assert G.det()==-g*g<0
        c=s.Matrix([[0,1],[0,0]])/s.sqrt(b)
        T=s.diag(b,1)
        assert s.trace(-c*c.T*T**nt)/Z == -g
        gram0=s.trace(c.T*c*T**nt)/Z
        assert gram0+g==1/b
        for eps in [0,Q(1,2),1]:
            amp=T**eps*c*T**(nu-eps)
            assert s.simplify(s.trace(amp.T*amp)/Z-b**(2*eps-1)/Z)==0
print("6 literal AP boundary negative-Gram controls (even and odd torus; signed-cap value included); 18 fractional point-split norm/contact controls")
