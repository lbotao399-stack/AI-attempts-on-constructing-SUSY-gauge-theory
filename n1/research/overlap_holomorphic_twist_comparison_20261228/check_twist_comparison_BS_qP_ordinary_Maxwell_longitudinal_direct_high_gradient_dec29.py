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
K=k.dot(k);p0=k+l;P=p0.dot(p0);sn=k.dot(n);sm=k.dot(m);cN=-I*sn;cM=-I*sm
vg=-I*(sn*m-sm*n)
def term(z2,z3,p,d,e):
 sN=I*p.dot(n)
 return (-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
allres=defaultdict(lambda:S.S(0))
for d,e in [(1,2),(2,1),(0,2),(2,0)]:
 dirs=[pm,pm,pn];slots=[3,3,2];r=k+u*dirs[d];p=p0+u*dirs[d]
 b=l
 R=-gam(p)*gam(b)*gam(r)*gam(vg)
 ns=term(R[2,slots[d]],R[3,slots[d]],p,d,e)
 M=-K*(n*b.dot(m)-m*b.dot(n))-I*((2*k+l).dot(b)*vg+2*l*vg.dot(b)-2*b*l.dot(vg))
 R=I*gam(p)*gam(M)
 ng=term(R[2,slots[d]],R[3,slots[d]],p,d,e)
 # Fourier convention: ext q derivative normalized by (-i)^d; background f(y) X_e(y) Fourier i^e/e! ∂_dir^e e^-l²=(-2i)^e/e! (dir·l)^e e^-l²
 fac=(-I)**d*2*(-I)*I**(e+1)*(-2)**(e+1)/S.factorial(e+1)*dirs[e].dot(l)**(e+1)
 terms=defaultdict(lambda:S.S(0))
 for j in range(d+1):
  for i in range(d+1-j):
   coeff=S.expand(ns).coeff(u,d-i-j)
   if coeff!=0:terms[2+j,1+i]+=coeff*(-2*k.dot(dirs[d]))**j*(-2*p0.dot(dirs[d]))**i*fac
  coeff=S.expand(ng).coeff(u,d-j)
  if coeff!=0:terms[1,2+j]+=coeff*(-2*p0.dot(dirs[d]))**j*fac
 res=defaultdict(lambda:S.S(0))
 for (a,b),poly in terms.items():
  m0=moment_terms(S.expand(poly),a,b,e+1)
  for aa,z in m0.items():res[aa]+=z
 print('assignment',d,e,'lambda integrands',[(a,S.factor(z)) for a,z in sorted(res.items()) if S.expand(z)!=0],flush=True)
 for alpha,z in res.items():allres[e+(0 if H0 else 1),alpha]+=z
for e in (range(3) if H0 else range(1,4)):print('UV',e,S.integrate(allres[e,-1],(theta,0,1)))
UV=S.factor(sum(allres[e,-1] for e in (range(3) if H0 else range(1,4))));print('UVcombined',UV,S.integrate(UV,(theta,0,1)))
total=0
for (e,alpha),z in sorted(allres.items()):
 if alpha<0:continue
 total+=S.factor(z/(theta*(1-theta))**(alpha+1)*S.factorial(alpha)*S.factorial(e+1)/S.factorial(alpha+e+2))
print('finite positive alpha total',S.factor(total));print('pole',S.limit((1-theta)*total,theta,1));print('integral',S.integrate(S.cancel(total),(theta,0,1)))

UVfinite=0
for e in (range(3) if H0 else range(1,4)):
 z=S.expand(allres[e,-1]);v=-S.integrate(z*(S.log(theta)+S.log(1-theta)+S.harmonic(e+1)),(theta,0,1))
 print('UV finite',e,v);UVfinite+=v
pole=S.limit((1-theta)*total,theta,1)
reg=S.cancel(total-pole/(1-theta))
fin=S.integrate(reg,(theta,0,1))
print('finite alpha-positive with pole removed',fin,'UVfinite',S.simplify(UVfinite),'sum',S.simplify(fin+UVfinite))

assert S.integrate(UV,(theta,0,1))==(S.Rational(1,72) if H0 else 0) and pole==0 and S.simplify(fin+UVfinite)==(S.Rational(1,480) if H0 else 0)
print('PASS exact ordinary direct gradient Schwinger ledger')
