"""Exact native spin-charge matrices; paired antiunitary and transpose check."""
import sympy as s
I=s.I
g=(s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]))
G=s.diag(1,1,-1,-1)
J=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
C=-J*G
assert J*J.conjugate()==-s.eye(4)
assert all(J*h.conjugate()*J.inv()==h for h in (*g,G))
assert C==C.conjugate() and C.T==-C and C*C==-s.eye(4)
assert C.conjugate().T*C==s.eye(4)
print("PASS exact four actual native gamma and chiral grading under paired spin antiunitary; real skew-unitary charge C²=-1.")
