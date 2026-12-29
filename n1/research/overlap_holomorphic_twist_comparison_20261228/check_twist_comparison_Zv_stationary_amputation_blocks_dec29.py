import sympy as s,random
random.seed(217)
n=2; I=s.eye(n); Z=s.zeros(n); J=s.Matrix([[0,1],[-1,0]]); Pp=s.diag(1,1,0,0); G=s.diag(1,1,-1,-1); I4=s.eye(4);C=s.diag(J,J)
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
def proj(x):
 a=(I+x.T*x).inv();return block(a,a*x.T,x*a,x*a*x.T)
def ck(a,b):return a==b
count=0
for trial in range(16):
 x=s.Matrix([[random.randint(-2,2) for j in range(n)]for i in range(n)])
 if x.det()==0:x+=3*I
 p=proj(x);D=(I4+G*(2*p-I4))/2; dinv=block(I,-x.T,x,I)
 assert ck(D*dinv,I4); count+=1
 assert ck(Dinv:=D.inv(),dinv);count+=1
 assert ck(G*(dinv-I4)+(dinv-I4)*G,s.zeros(4));count+=1
 S=(dinv-I4)*C.inv()
 assert ck(S.inv(),C*D*(I4-D).inv());count+=1
 M=dinv*Pp
 assert ck(p*M*(I4-p),M-p);count+=1
 b=s.Matrix([[random.randint(-2,2) for j in range(4)]for i in range(4)])
 c=(I4-p)*b*p; e=s.symbols('e')
 # effective projection first derivative from Q=P+eC, full inverse I+e²C^TC on ambient
 # at order1 simply Q Q^T, exact first term because inverse has zero derivative
 q=p+e*c; dproj=(q*q.T).diff(e).subs(e,0)
 assert ck(dproj,c+c.T);count+=1
 assert ck(p*dproj+dproj*p,dproj);count+=1
 dD=G*dproj; dM=-dinv*dD*dinv*Pp
 assert ck(D*(-dinv*dD*dinv)+dD*dinv,s.zeros(4));count+=1
 # stationarity graph deformation only, reference P held: derivative of regular expression is P M' (1-P)
 assert ck(p*dM*(I4-p),-(p*dinv)*dD*(dinv*Pp*(I4-p)));count+=1
 y=s.Matrix([[random.randint(-1,1) for j in range(n)]for i in range(n)])
 xx=x+e*y; A0=(I+x.T*x).inv(); A1=-A0*(y.T*x+x.T*y)*A0
 dp=block(A1,A1*x.T+A0*y.T,y*A0+x*A1,y*A0*x.T+x*A1*x.T+x*A0*y.T)
 dm=block(Z,Z,y,Z)
 # Full reference derivative has covariance-covector terms; exact derivative of M-P only when effective matches ref.
 assert ck(dp*M*(I4-p)+p*dm*(I4-p)-p*M*dp,dm-dp);count+=1
print('stationary amputation finite rational block checks',count,'PASS')
