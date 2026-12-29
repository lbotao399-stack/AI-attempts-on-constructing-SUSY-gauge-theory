import sympy as S
from collections import defaultdict
from itertools import product
from fractions import Fraction
I=S.I;Z=S.zeros(2);Id2=S.eye(2)
sig=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
G=[Z.row_join(-I*a).col_join((I*a).row_join(Z)) for a in sig]+[Z.row_join(Id2).col_join(Id2.row_join(Z))]
n=S.Matrix([-I,-1,0,0]);m=S.Matrix([0,0,I,-1]);pn=S.Matrix([I/2,-S.Rational(1,2),0,0]);pm=S.Matrix([0,0,-I/2,-S.Rational(1,2)])
k=S.Matrix(S.symbols('k0:4'));l=S.Matrix(S.symbols('l0:4'));u=S.symbols('u');theta=S.symbols('t',positive=True)
def gam(x):return sum((a*b for a,b in zip(x,G)),S.zeros(4))
def gif(power):
 # Gaussian normalized moment of coordinate in exp(-x²)
 return S.Rational(S.factorial2(power-1),2**(power//2)) if power else S.S(1)
def monomials(poly):
 return S.Poly(poly,*k,*l).terms()
def moment_terms(poly,a,b,e):
 res=defaultdict(lambda:S.S(0));fac=1/(S.factorial(a-1)*S.factorial(b-1))
 for ex,coef in monomials(poly):
  if coef==0:continue
  pairs=[]
  for p,q in zip(ex[:4],ex[4:]):
   if (p+q)%2:break
   pairs.append([(j,p-j+q, S.binomial(p,j)*(-1)**(p-j)*gif(j)*gif(p-j+q)*theta**(p-j)) for j in range(0,p+1,2)])
  if len(pairs)!=4:continue
  for tt in product(*pairs):
   J=sum(y[1] for y in tt);alpha=J//2-e-1
   # same alpha corresponds same Gaussian B denominator beta, λ exponent
   res[alpha]+=coef*fac*S.prod(y[2] for y in tt)*theta**(b-1)*(1-theta)**(a-1)
 return res
K=k.dot(k);p0=k+l;P=p0.dot(p0);sn=k.dot(n);sm=k.dot(m);cN=-I*sn;cM=-I*sm
vg=-I*(sn*m-sm*n)
from itertools import permutations
N,M=4,5
xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
cases=[
 ('M1',[(1,xx,xx,(M,)),(-1,xx,yy,(N,))],[(3,()),(3,()),(2,(N,N))]),
 ('M2',[(1,xx,yy,(M,)),(-1,yy,yy,(N,))],[(3,()),(3,(M,)),(2,(N,))]),
 ('N1',[(1,xx,zz,()),(-1,yy,uu,())],[(3,()),(3,()),(2,(N,N))]),
 ('N2',[(1,xx,vv,()),(-1,yy,zz,())],[(3,()),(3,(M,)),(2,(N,))]),
 ('PC',[(1,uu,vv,()),(-1,zz,zz,())],[(3,()),(3,(M,)),(2,(N,N))])]
def D(p,vs):return S.prod(I*p.dot(n if a==N else m) for a in vs)
def term(R,p,d,e,f,PT,targets):
 val=0
 for co,X,Y,cv in PT:
  for hit in [0,1]:
   hard=[X,Y][hit];spec=[X,Y][1-hit]
   if spec!=targets[f]:continue
   val-=co*R[hard[0],targets[d][0]]*D(p,hard[1])*D(-k,cv)
 return val
import sys
GF=int(sys.argv[1]) if len(sys.argv)>1 else 1
expected={1:[S.Rational(1,3),-S.Rational(7,4),S.Rational(5,3),-S.Rational(3,4),-S.Rational(5,6)],0:[S.Rational(2,3),-S.Rational(5,2),S.Rational(2),-S.Rational(7,6),-S.Rational(1)]}
uvs=[S.Rational(4,3),S.Rational(-6),S.Rational(8,3),S.Rational(-2),S.Rational(-4,3)]
for ix,(name,PT,targets) in enumerate(cases):
 print(name,flush=True)
 allres=defaultdict(lambda:S.S(0))
 for dc,ec,fc in permutations(range(3)):
  dirs=[pn if z[0]==2 else pm for z in targets];slots=[z[0] for z in targets]
  d,e=len(targets[dc][1]),len(targets[ec][1])
  r=k+u*dirs[dc];p=p0+u*dirs[dc]
  b=S.Matrix([x[1,slots[ec]] for x in G])
  R=-gam(p)*gam(b)*gam(r)*gam(vg)
  ns=term(R,p,dc,ec,fc,PT,targets)
  MM=-K*(n*b.dot(m)-m*b.dot(n))-I*(b*k.dot(vg)+(k+l)*b.dot(vg))*GF
  R=I*gam(p)*gam(MM)
  ng=term(R,p,dc,ec,fc,PT,targets)
  fac=(-I)**d*(-2*I)**e/S.factorial(e)*dirs[ec].dot(l)**e
  terms=defaultdict(lambda:S.S(0))
  for j in range(d+1):
   for i in range(d+1-j):
    coeff=S.expand(ns).coeff(u,d-i-j)
    if coeff!=0:terms[2+j,1+i]+=coeff*(-2*k.dot(dirs[dc]))**j*(-2*p0.dot(dirs[dc]))**i*fac
   coeff=S.expand(ng).coeff(u,d-j)
   if coeff!=0:terms[1,2+j]+=coeff*(-2*p0.dot(dirs[dc]))**j*fac
  res=defaultdict(lambda:S.S(0))
  for (a,b),poly in terms.items():
   m0=moment_terms(S.expand(poly),a,b,e)
   for aa,z in m0.items():res[aa]+=z
  print('assignment',dc,ec,fc,'lambda integrands',[(a,S.factor(z)) for a,z in sorted(res.items()) if S.expand(z)!=0],flush=True)
  for alpha,z in res.items():allres[e,alpha]+=z
 uv=sum(S.integrate(allres[e,-1],(theta,0,1)) for e in range(3))
 uvFinite=sum(-S.integrate(S.expand(allres[e,-1])*(S.log(theta)+S.log(1-theta)+S.harmonic(e+1)),(theta,0,1)) for e in range(3))
 pole=0;shift=0;posFinite=0
 for (e,alpha),z in sorted(allres.items()):
  if alpha<0:continue
  ZZ=S.factor(z/(theta*(1-theta))**(alpha+1)*S.factorial(alpha)*S.factorial(e+1)/S.factorial(alpha+e+2))
  rr=S.limit((1-theta)*ZZ,theta,1)
  assert S.limit(theta*ZZ,theta,0)==0
  PP=S.cancel(ZZ-rr/(1-theta));f0=S.integrate(PP,(theta,0,1));hh=rr*(S.harmonic(e+1)-S.harmonic(alpha))
  pole+=rr;posFinite+=f0;shift+=hh
 print('RESULT',name,'UV',uv,'soft',pole,'UVfinite',uvFinite,'posfinite',posFinite,'shift',shift,'COMMON',S.simplify(uvFinite+posFinite+shift),flush=True)
 assert uv==pole==uvs[ix]
 assert S.simplify(uvFinite+posFinite+shift)==expected[GF][ix]
print('PASS held lower partial ledger; GF=',GF,'not full gauge-restored result')
