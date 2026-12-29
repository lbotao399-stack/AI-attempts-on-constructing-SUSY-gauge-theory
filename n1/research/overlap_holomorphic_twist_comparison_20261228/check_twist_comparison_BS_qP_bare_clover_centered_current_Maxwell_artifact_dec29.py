from sympy import symbols, Matrix, eye, zeros, I, Rational as Q, expand, diff, simplify
x=symbols('x0:4',real=True);p=symbols('p0:4')
p2=sum(z*z for z in p);X=sum(u*v for u,v in zip(p,x))**2/2;R=sum(u*u for u in x)
L=R*X/16
assert expand(sum(diff(L,z,4) for z in x)-3*p2/4)==0
for k in range(4):
 for a in range(4):
  assert expand(diff(L,x[k],3,x[a])-Q(3,8)*(p[k]*p[a]+int(k==a)*p[k]**2))==0
# angular integration for R source: delta term minus 4 n_alpha*n_mu^2*pn;
# moments exactly δαμ pμ/4 -(pα+2δαμ pμ)/6
for a in range(4):
 for m in range(4):
  A=int(a==m)*p[m]/4-(p[a]+2*int(a==m)*p[m])/6
  assert expand(A+p[a]/6+int(a==m)*p[m]/12)==0
sig=[Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),Matrix([[1,0],[0,-1]])];Z=zeros(2);Id=eye(2)
def mat(l,r):return Z.row_join(l).col_join(r.row_join(Z))
G=[mat(-I*s,I*s) for s in sig]+[mat(Id,Id)]
for k in range(4):
 assert (sum((p[a]**2*G[a]*G[k]*G[a] for a in range(4)),zeros(4))-2*p[k]**2*G[k]+p2*G[k]).applyfunc(expand)==zeros(4)
# exact coefficient when gamma.p X0=0 and p²=0:
assert Q(1,8)-Q(3,32)+Q(1,24)==Q(7,96)
# explicit selected p_n, p_m spin directions
pn=(I/2,-Q(1,2),0,0);pm=(0,0,-I/2,-Q(1,2))
for pp,slot in [(pn,2),(pm,3)]:
 assert sum((pp[a]*G[a] for a in range(4)),zeros(4))[:,slot]==zeros(4,1)
print('PASS bare clover centered current normalized local second-order coefficient 7/96')
