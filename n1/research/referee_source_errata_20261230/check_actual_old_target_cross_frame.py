import sympy as s
i=s.I
e=s.Matrix([[0,1],[-1,0]])
z=s.zeros(2); u=s.eye(2)
B=lambda a,b,c,d: a.row_join(b).col_join(c.row_join(d))
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-i],[i,0]]),s.diag(1,-1)]
g=[s.kronecker_product(p[1],q) for q in p]+[s.kronecker_product(p[0],u)]
G=g[0]*g[1]*g[2]*g[3]
C0=-B(e,z,z,e)*G
Ct=B(e,z,z,-e)
assert C0==-Ct
S0=C0*g[3]; St=Ct*g[3]
T=-G*g[3]; R=i*G*g[3]
assert T==i*R and T==B(z,-u,u,z)
assert T.T*Ct*T==C0
assert T.conjugate()*S0*T.inv()==-St.T
assert all(T*x*T.inv()==(-x if j==3 else x) for j,x in enumerate(g))
for sg in [-1,1]:
    P=(s.eye(4)+sg*G)/2
    Popp=(s.eye(4)-sg*G)/2
    assert T.T*Ct*P*T==C0*Popp
    assert s.trace((C0*P).T*(-C0.inv()))==2
    assert s.trace((Ct*P).T*(-Ct.inv()))==2
assert T*(-C0.inv())*T.T==-Ct.inv()
assert S0[:2,2:]==-e
assert T[:2,2:]==-u
for j,x in enumerate(g):
    old=x*C0.inv()*S0.T
    target=x*Ct.inv()*St.T
    assert old==target
print("PASS exact opposite-C cross-frame T; adjoint, both bilinears, contact6, charge blocks, invariant gamma C^-1 S^T")
