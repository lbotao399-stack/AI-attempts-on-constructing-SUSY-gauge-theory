import sympy as s
R=s.Rational
# Exactly one bad site, uniform index; full pin matrices with two parent block rows.
# Q is averaging coisometry over two groups of N/2 sites.
for N in [4,8,16,32]:
 n=N//2
 Q=s.Matrix(2,N,lambda i,j: 1/s.sqrt(n) if j//n==i else 0)
 assert Q*Q.T==s.eye(2)
 I=s.eye(N); M0=I+Q.T*Q
 A0=I-Q.T*Q/2
 assert M0*A0==I
 v=s.Matrix([(-1)**j*(j+1) for j in range(N)])
 acc=0; Sch=s.zeros(2); invsq=0
 for a in range(N):
  e=I[:,a]; D=e*e.T
  M=M0+D
  # Sherman Morrison independent verification exact
  A=A0-A0*e*e.T*A0/(1+(e.T*A0*e)[0])
  assert M*A==I
  acc+=(v.T*D.T*D*v)[0]/N
  invsq+=((A-A0)*v).dot((A-A0)*v)/N
  Sch+=3*(Q*(A0-A)*Q.T)/N
 assert acc==v.dot(v)/N
 assert invsq<= (A0*v).dot(A0*v)/N
 # Target Schur =3I-3Q A Q^T; explicit correction.
 expected=s.eye(2)*R(3,2*(8*n-2)) # derivation: 3/(4n)/(2-1/(2n)) * n/N = 3/[4(4n-1)]
 # correct simplify: 3/(8n-2) * 1/2 = 3/(16n-4)
 assert Sch==expected
 print('N',N,'local moment 1/N',R(1,N),'global bad prob',1,'rms defect ratio squared',acc/v.dot(v),'avg Schur correction diag',Sch[0,0],'inverse RMS bound verified')
# Two-state mixture, V labels exactly bad/good, bad case with probability epsilon.
# Defect D=I iff V=1; unconditioned mean epsilon, conditioned sup 1.
for N in [4,16,64]:
 p=R(1,N); Dbar=p
 assert Dbar==p and max(0,1)==1
 # Conditionally M0=I, M=I+D; inverse diff 1/2 on bad, 0 on good.
 print('joint mixed local moment',p,'sup conditional',1,'avg inv diff',p/2,'sup conditional inv diff',R(1,2))
# Jensen quadratic energy under a probability mixture. Symbolic identity:
p,x,y=s.symbols('p x y', real=True)
assert s.expand(p*x*x+(1-p)*y*y-(p*x+(1-p)*y)**2-p*(1-p)*(x-y)**2)==0
print('Jensen two-state square exact identity PASS')
# For Gaussian Z centered variance sigma², E||m+Z||²=||m||²+d sigma².
# Gamma integral for squared Euclidean standard normals, X=||Z||²:
# E X^j=2^j Γ(d/2+j)/Γ(d/2); use exact integer dimensions 2,3,4,12.
for d in [2,3,4,12]:
 t=s.symbols('t',positive=True)
 pdf=t**(R(d,2)-1)*s.exp(-t/2)/(2**R(d,2)*s.gamma(R(d,2)))
 for j in [0,1,2,3]:
  a=s.integrate(t**j*pdf,(t,0,s.oo))
  assert s.simplify(a-2**j*s.gamma(R(d,2)+j)/s.gamma(R(d,2)))==0
 print('chi-square gamma moments d',d,'mean',d,'second',d*(d+2))
