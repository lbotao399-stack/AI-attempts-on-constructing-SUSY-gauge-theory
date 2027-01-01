import sympy as s,itertools as it
I=s.I;J=s.Matrix([[0,1],[-1,0]]);Z=s.zeros(2); eye=s.eye(2);I4=s.eye(4)
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[block(Z,-I*t,I*t,Z)for t in p]+[block(Z,eye,eye,Z)];ch=s.diag(1,1,-1,-1);C=block(-J,Z,Z,J);Ci=C.inv();up=J.inv()
planes=list(it.combinations(range(4),2));Fspin=[(G[a]*G[b]*Ci)[:2,:2]for a,b in planes]
# All momenta are integer multiples of k=(0,0,0,pi/2).
def trig(n,mu):return (s.sin(s.pi*n/2),s.cos(s.pi*n/2)) if mu==3 else (s.S(0),s.S(1))
def spec(n):
 w=3-sum(trig(n,mu)[1]for mu in range(4));ss=sum((trig(n,mu)[0]*G[mu]for mu in range(4)),s.zeros(4));W=s.sqrt(w*w+sum(trig(n,mu)[0]**2 for mu in range(4)));H=ch*(w*I4+I*ss);sg=H/W
 return W,[(I4-sg)/2,(I4+sg)/2],(I4+ch*sg)/2
def V(pin,k,mu):
 t=pin+s.Rational(k,2);sn,co=trig(t,mu);return ch*(co*G[mu]-I*sn*I4)
def D1(pin,k,mu):
 eo,Po,_=spec(pin+k);ei,Pi,_=spec(pin);v=V(pin,k,mu)
 return ch*(Po[0]*v*Pi[1]+Po[1]*v*Pi[0])/(eo+ei)
def D2ord(pin,k,l,mu,nu):
 E=[spec(pin+k+l),spec(pin+l),spec(pin)];a,b=V(pin+l,k,mu),V(pin,l,nu);Y=s.zeros(4)
 for rs in it.product(range(2),repeat=3):
  if rs[0]==rs[1]==rs[2]:continue
  minor=1 if sum(rs)==1 else 0;j=rs.index(minor);u,v=[i for i in range(3)if i!=j]
  xx=[(2*rs[d]-1)*E[d][0]for d in range(3)]
  dd=s.Rational(2*(2*minor-1),1)/((xx[j]-xx[u])*(xx[j]-xx[v]))
  Y+=dd*(E[0][1][rs[0]]*a*E[1][1][rs[1]]*b*E[2][1][rs[2]])
 return ch*Y/2
def eps3(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if(a,b,c)in[(0,1,2),(1,2,0),(2,0,1)]else -1
AD=[s.Matrix(3,3,lambda b,c:eps3(a,c,b))for a in range(3)]
def gi(mu,c):return 3*mu+c
def si(mu,c,t=0):return 12+12*t+3*mu+c
def flinear(n):
 kh=[2*trig(s.Rational(n,2),i)[0]for i in range(4)];cs=[trig(s.Rational(n,2),i)[1]for i in range(4)]
 return s.Matrix(6,4,lambda m,d:I*cs[planes[m][0]]*cs[planes[m][1]]*(kh[planes[m][0]]*int(d==planes[m][1])-kh[planes[m][1]]*int(d==planes[m][0])))
def F(n,mu):return sum((Fspin[m]*flinear(n)[m,mu]for m in range(6)),s.zeros(2))
B=s.zeros(36)
# dprime at k4=pi/2 equals 1/2.
for mu,nu,c in it.product(range(4),range(4),range(3)):
 v=sum(up[a,b]*F(1,nu)[b,0]*F(-1,mu)[a,0] for a,b in it.product(range(2),repeat=2))
 B[gi(mu,c),gi(nu,c)]=-v/s.Integer(48)
C0=s.diag(s.eye(12)/2,s.kronecker_product(-spec(1)[2].inv()*Ci,s.eye(3)),s.kronecker_product(Ci,s.eye(3)))
ext=[(0,2),(2,2)]
def V1(e):
 M=s.zeros(36);ss,c=ext[e]
 for mu,sg in it.product(range(4),[-1,1]):
  d=C*D1(-sg,sg,mu)
  for a,t,r in it.product(range(3),range(4),range(3)):
   v=d[ss,t]*AD[a][c,r]
   if sg==1:M[si(t,r),gi(mu,a)]+=v
   else:M[gi(mu,a),si(t,r)]+=v
 return M
V2=s.zeros(36);s1,c1=ext[0];s2,c2=ext[1]
for mu,nu in it.product(range(4),repeat=2):
 if mu==nu:continue # B gauge diagonal antisym zero, irrelevant in trace with C0
 d1=C*D2ord(0,-1,1,mu,nu);d2=C*D2ord(0,1,-1,nu,mu)
 for a,b in it.product(range(3),repeat=2):
  AB=AD[a]*AD[b];BA=AD[b]*AD[a]
  V2[gi(mu,a),gi(nu,b)]=((d1[s1,s2]*AB[c1,c2]+d2[s1,s2]*BA[c1,c2])-(d1[s2,s1]*AB[c2,c1]+d2[s2,s1]*BA[c2,c1]))/2
B0=B*C0;M1=V1(0)*C0;M2=V1(1)*C0;M3=V2*C0
def strace(M):return s.trace(M[:12,:12])-s.trace(M[12:,12:])
t1=s.simplify((2/I)*(-strace(B0*M1*M2)+strace(B0*M2*M1))/2)
t2=s.simplify((2/I)*strace(B0*M3)/2)
print('exact axis k4=pi/2',t1,t2,s.simplify(t1+t2))
