# Exact AP phase and 45-digit mpmath outward-interval replay.
# Run with python; output bounds printed as approximate diagnostics only.
from mpmath import iv
from itertools import product
iv.dps=45
sqrt=iv.sqrt
def c(x):return iv.mpc(x.real,-x.imag)
z=iv.mpc(sqrt(2+sqrt(2))/2,sqrt(2-sqrt(2))/2)
Z=[z**(2*j+1) for j in range(8)]
def adj(X): return iv.matrix([[c(X[j,i]) for j in range(X.rows)] for i in range(X.cols)])
def diag(v):return iv.matrix([[v[i] if i==j else 0 for j in range(len(v))]for i in range(len(v))])
def solve(q,y):return iv.matrix([[q[i,j]/(y[i]+y[j]) for j in range(16)] for i in range(16)])
def v(k0,t1,t2):
 return iv.matrix([[(iv.j*k0*(Z[j//2]**t1/Z[i//2]**t1-Z[j//2]**t2/Z[i//2]**t2)/8) if (i+j)%2 else 0 for j in range(16)]for i in range(16)])
blocks=[]
for signs in product([1,-1],repeat=3):
 a=3-sum(signs)
 xs=[a-(c(z) if i%2==0 else z) for i,z in enumerate([w for w in Z for j in range(2)])]
 X=diag(xs)
 y=[sqrt((x*c(x)).real) for x in xs]
 U=diag([1/u for u in y])
 Xa=v(signs[0],1,2);Xb=v(signs[0],6,5)
 Qa=adj(X)*Xa+adj(Xa)*X;Qb=adj(X)*Xb+adj(Xb)*X
 Ya=solve(Qa,y);Yb=solve(Qb,y);Yab=solve(-Ya*Yb-Yb*Ya,y)
 Ua=-U*Ya*U;Ub=-U*Yb*U;Uab=U*Ya*U*Yb*U+U*Yb*U*Ya*U-U*Yab*U
 Ma=Xa*U+X*Ua;Mb=Xb*U+X*Ub;Mab=Xa*Ub+Xb*Ua+X*Uab
 blocks.append(([x/u for x,u in zip(xs,y)],[Mab[i,i] for i in range(16)],[(i,j,Ma[i,j]*Mb[j,i]) for i in range(16) for j in range(16) if (i+j)%2]))
from fractions import Fraction
def endpoints(x):
 return x.numerator,x.denominator
def fmp(f):
 return iv.mpf(f.numerator)/f.denominator
def enclosure(a,b):
 # Fraction endpoints are exactly sorted; outward rounding encloses their division.
 ra,rb=(1-b)/(1+b),(1-a)/(1+a)
 r=iv.mpf([fmp(ra).a,fmp(rb).b])
 tot=iv.mpf(0)
 for v, direct, cross in blocks:
  ws=[(1+r*c(z))/((1-r)**2+2*r*(1+z.real)) for z in v]
  for j,d in enumerate(direct):tot+=(ws[j]*d).real
  for j,k,d in cross:tot-=(r*ws[j]*ws[k]*d).real
 return 2*tot
def bracket(code,a,b,depth=0):
 z=enclosure(a,b)
 if (code==1 and z.a>0) or (code==-1 and z.b<0):return [(a,b,z)]
 if depth>=18:raise AssertionError((a,b,z))
 m=(a+b)/2
 return bracket(code,a,m,depth+1)+bracket(code,m,b,depth+1)
for code,l,h in [(-1,'0','.01'),(1,'.05','.50'),(-1,'.65','1')]:
 bags=bracket(code,Fraction(l),Fraction(h))
 a=min(float(z.a)for l,h,z in bags);b=max(float(z.b)for l,h,z in bags)
 print('band',code,l,h,len(bags),a,b,flush=True)
for m,side in [('0',-1),('.020',-1),('.025',1),('.55',1),('.58',-1),('1',-1)]:
 z=enclosure(Fraction(m),Fraction(m)); assert z.a>0 if side>0 else z.b<0
 print('point',m,z,flush=True)
