import sympy as s
I=s.I
J2=s.Matrix([[0,1],[-1,0]])
J=s.diag(J2,J2)
G=s.diag(1,1,-1,-1)
identity=s.eye(4)
E=identity.row_join(J)
Rspin=s.Matrix([[s.Rational(3,5),s.Rational(4,5)*I],[s.Rational(4,5)*I,s.Rational(3,5)]])
assert Rspin*J2==J2*s.conjugate(Rspin)
Rspace=s.BlockMatrix([[s.Rational(3,5)*s.eye(2),s.Rational(4,5)*s.eye(2)],[-s.Rational(4,5)*s.eye(2),s.Rational(3,5)*s.eye(2)]]).as_explicit()
P=Rspace*s.diag(1,1,0,0)*Rspace.T
Q=identity+s.Rational(1,7)*P
C=G*J
mass=s.Rational(1,101)
def source(Q):
    return -J*(Q*G*Q-G)/2+mass*Q.T*C*Q
def contact(P):
    return (2*P-identity)*J
def star(X,b): return s.conjugate(X) if b else X
M=source(Q)
K=contact(P)
Z=-M*(identity+K*M).inv()
Y=E.T*Z*E
n=0
for b in [0,1]:
  for r in [0,1]:
    A=s.diag(Rspin,s.diag(I,-I))
    if r:
      A=s.BlockMatrix([[s.zeros(2),s.eye(2)],[s.eye(2),s.zeros(2)]]).as_explicit()*A
    eps=(-1)**r
    assert s.simplify(A*J*A.T-J)==s.zeros(4)
    assert s.simplify(A*G*A.H-eps*G)==s.zeros(4)
    Pg=A*star(P,b)*A.H
    if r: Pg=identity-Pg
    Qg=A*star(Q,b)*A.H
    Mg=source(Qg)
    Kg=contact(Pg)
    c=b^r
    if r:
      S=s.BlockMatrix([[s.zeros(4),-I*s.conjugate(A)],[I*A,s.zeros(4)]]).as_explicit()
      L=I*J*A
    else:
      S=s.diag(s.conjugate(A),A)
      L=s.conjugate(A)
    tests=[S*E.T-E.T*L, Mg-L*star(M,c)*L.T, Kg-L.T.inv()*star(K,c)*L.inv()]
    Zg=-Mg*(identity+Kg*Mg).inv()
    Yg=E.T*Zg*E
    tests.append(Yg-S*star(Y,c)*S.T)
    for X in tests:
      assert X.applyfunc(s.simplify)==s.zeros(*X.shape), (b,r,X)
      n+=1
    for k in range(1,4):
      assert s.simplify(s.trace((Mg*Kg)**k)-star(s.trace((M*K)**k),c))==0
      n+=1
print(f"PASS {n} exact congruence/paired-tag/trace identities across four native (b,r) cases")
