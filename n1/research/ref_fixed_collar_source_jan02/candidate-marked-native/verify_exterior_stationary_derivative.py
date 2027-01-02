import sympy as s
from itertools import combinations
I=s.I
n=3
D=2**n
eye=s.eye(n); idf=s.eye(D)
P=s.diag(1,1,0)
S=s.Matrix([[0,0,2+I],[0,0,-1+2*I],[-2+I,1+2*I,0]])
assert S.H==-S
dP=S*P-P*S
assert dP.H==dP and dP*P+P*dP==dP
F=s.Matrix([[1,3+I,2],[2-I,4,2*I],[1+I,3-I,5]])
dF=s.Matrix([[1,I,3],[-2,1,2],[3+I,2-I,-1]])
T=(eye-P)*F*P
dT=-dP*F*P+(eye-P)*dF*P+(eye-P)*F*dP
A=eye+T
B=(eye-P)*(dF-S*F+F*S)*P
assert T*T==s.zeros(n)
assert s.simplify((dT+A*S-S*A)*A.inv()-B)==s.zeros(n)
def put(i):
 m=s.zeros(D)
 for mask in range(D):
  if mask>>i&1==0:
   m[mask|1<<i,mask]=(-1)**((mask&((1<<i)-1)).bit_count())
 return m
c=[put(i) for i in range(n)]; a=[x.T for x in c]
def dg(M): return sum((M[i,j]*c[i]*a[j] for i in range(n) for j in range(n)),s.zeros(D))
def lin(ops,vec): return sum((vec[i]*ops[i] for i in range(len(ops))),s.zeros(D))
def quant(M):
 R=s.zeros(D)
 for i in range(D):
  iset=[j for j in range(n) if i>>j&1]
  for k in range(D):
   kset=[j for j in range(n) if k>>j&1]
   if len(iset)==len(kset): R[i,k]=M.extract(iset,kset).det()
 return R
def qdot(M,Mp):
 R=s.zeros(D)
 for i in range(D):
  iset=[j for j in range(n) if i>>j&1]
  for k in range(D):
   kset=[j for j in range(n) if k>>j&1]
   if len(iset)==len(kset):
    for j in range(len(kset)):
     b=M.extract(iset,kset); b[:,j]=Mp.extract(iset,[kset[j]])
     R[i,k]+=b.det()
 return R
U=quant(A); Up=qdot(A,dT)
def z(M): return s.simplify(M)==s.zeros(*M.shape)
assert z(Up-dg(dT*A.inv())*U)
assert z(U*dg(S)-dg(A*S*A.inv())*U)
draw=[lin(a,P.conjugate()[:,i]) for i in range(n)]+[lin(c,(eye-P)[:,i]) for i in range(n)]
drawp=[lin(a,dP.conjugate()[:,i]) for i in range(n)]+[lin(c,-dP[:,i]) for i in range(n)]
Lam=s.diag(S.conjugate(),S)
for i in range(2*n):
 assert z(drawp[i]-dg(S)*draw[i]+draw[i]*dg(S)+lin(draw,Lam[:,i]))
 assert z(dg(B)*draw[i]-draw[i]*dg(B))
 for j in range(2*n): assert z(draw[i]*draw[j]+draw[j]*draw[i])
def word(ops,inds):
 R=idf
 for i in inds:R=R*ops[i]
 return R
terms={u:s.Integer(j+1)+(j%3)*I for j,u in enumerate(combinations(range(2*n),2))}
termp={u:(-1)**j*(j+2) for j,u in enumerate(terms)}
H=sum((v*word(draw,u) for u,v in terms.items()),s.zeros(D))
Hp=sum((termp[u]*word(draw,u)+v*(drawp[u[0]]*draw[u[1]]+draw[u[0]]*drawp[u[1]]) for u,v in terms.items()),s.zeros(D))
Hcov=sum((termp[u]*word(draw,u)-v*(lin(draw,Lam[:,u[0]])*draw[u[1]]+draw[u[0]]*lin(draw,Lam[:,u[1]])) for u,v in terms.items()),s.zeros(D))
assert z(Hp-dg(S)*H+H*dg(S)-Hcov)
assert z(H*Hcov-Hcov*H)
def expnil(X):return sum((X**k/s.factorial(k) for k in range(4)),s.zeros(D))
E=expnil(H)
Ep=sum((sum((H**j*Hp*H**(k-1-j) for j in range(k)),s.zeros(D))/s.factorial(k) for k in range(1,4)),s.zeros(D))
assert z(Ep-dg(S)*E+E*dg(S)-Hcov*E)
p=s.eye(D)[:,3]; theta=s.Rational(2,3); pigmentp=s.Rational(3,7)
pp=(dg(S)+I*theta*idf)*p
q=E*U*p
qp=Ep*U*p+E*Up*p+E*U*pp-pigmentp*q
assert z(qp-(dg(S)+dg(B)+Hcov+(I*theta-pigmentp)*idf)*q)
print("PASS complex skew-Hermitian connection, exact 36 CAR pairs, 6 covariant derivatives, off-diagonal correction, determinant derivative, even-board and full state transport")
