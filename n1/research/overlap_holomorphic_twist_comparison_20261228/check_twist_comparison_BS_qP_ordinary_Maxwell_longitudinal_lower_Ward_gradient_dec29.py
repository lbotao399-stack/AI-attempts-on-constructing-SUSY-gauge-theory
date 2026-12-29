import sympy as S
import sys
H0=bool(int(sys.argv[1])) if len(sys.argv)>1 else False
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
   res[alpha]+=coef*fac*S.prod(y[2] for y in tt)*theta**(b-1)*(1-theta)**(a-1)*(-S.Rational(e,2)/(1+S.Rational(J,2)) if H0 else 1)
 return res
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

from itertools import permutations
K=k.dot(k);p0=k+l;P=p0.dot(p0);sn=k.dot(n);sm=k.dot(m);vg=-I*(sn*m-sm*n)
dirs=[pm,pm,pn];slots=[3,3,2]
def D(p,vs):return S.prod(I*p.dot(n if a==N else m) for a in vs)
allres=defaultdict(lambda:S.S(0))
for d,e,f in permutations(range(3)):
 p=p0+u*dirs[d]
 R=I*gam(p)*gam(vg)
 num=0
 for co,X,Y,cv in PT:
  for hit in [0,1]:
   hard=[X,Y][hit];spec=[X,Y][1-hit]
   if spec!=targets[f]:continue
   # -cXY=+2, times literal co
   num+=2*S.Rational(co.numerator,co.denominator)*R[hard[0],slots[d]]*D(p,hard[1])*D(-k,cv)
 fac=(-I)**d*2*I**(e+1)*(-2)**(e+1)/S.factorial(e+1)*dirs[e].dot(l)**(e+1)
 res=defaultdict(lambda:S.S(0))
 for j in range(d+1):
  coeff=S.expand(num).coeff(u,d-j)
  if coeff==0:continue
  m0=moment_terms(S.expand(coeff*(-2*p0.dot(dirs[d]))**j*fac),1,1+j,e+1)
  for a,z in m0.items():res[a]+=z
 print(d,e,f,[(a,S.factor(z)) for a,z in sorted(res.items()) if S.expand(z)!=0],flush=True)
 for a,z in res.items():allres[e+(0 if H0 else 1),a]+=z
uv=0;uvFinite=0;poles=0;posFinite=0;shift=0
for (ee,alpha),z in sorted(allres.items()):
 if alpha==-1:
  uv+=S.integrate(z,(theta,0,1));uvFinite-=S.integrate(z*(S.log(theta)+S.log(1-theta)+S.harmonic(ee+1)),(theta,0,1));continue
 if alpha<0:print('unexpected power UV',ee,alpha,z);continue
 Z=S.factor(z/(theta*(1-theta))**(alpha+1)*S.factorial(alpha)*S.factorial(ee+1)/S.factorial(alpha+ee+2))
 r=S.limit((1-theta)*Z,theta,1);poles+=r;posFinite+=S.integrate(S.cancel(Z-r/(1-theta)),(theta,0,1));shift+=r*(S.harmonic(ee+1)-S.harmonic(alpha))
print('lower uv,soft,finiteUV,posFinite,shift,finite',uv,poles,uvFinite,posFinite,shift,S.simplify(uvFinite+posFinite+shift))

assert uv==(S.Rational(1,72) if H0 else 0) and poles==0 and S.simplify(uvFinite+posFinite+shift)==(-S.Rational(1,108) if H0 else 0)
print('PASS exact ordinary lower gradient Schwinger Ward ledger')
