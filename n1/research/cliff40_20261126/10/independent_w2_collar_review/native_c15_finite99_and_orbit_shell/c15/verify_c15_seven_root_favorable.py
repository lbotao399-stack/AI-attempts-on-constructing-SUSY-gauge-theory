from fractions import Fraction as F
from math import isqrt,factorial
S=2**100
def up(a,b):return -(-a//b)
def bessel(x,upper,deriv=False):
 f=up if upper else lambda p,q:p//q
 t=s=(S//2 if deriv else S)
 for k in range(1,96):
  t=f(t*x.numerator,x.denominator*k*(k+(2 if deriv else 1)));s+=t
 if upper:
  t=f(t*x.numerator,x.denominator*96*97)
  assert 2*x.numerator<x.denominator*97*98
  s+=2*t
 return s
def expx(x):
 a=sum(x**k/factorial(k) for k in range(24))
 return a,a+x**24/factorial(24)/(1-x/25)
def floor(v):return v.numerator//v.denominator
def ceil(v):return up(v.numerator,v.denominator)
n=131072
D0=D1=B0=B1=Bh=0
J0=J1=K0=Jch=0
for j in range(n):
 a=F(2*j,n)-1;b=a+F(2,n)
 q=1-max(abs(a),abs(b))**2
 sl=isqrt(q.numerator*S*S//q.denominator)
 q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
 su=isqrt(q.numerator*S*S//q.denominator)+1
 zl=bessel(416+160*a,False);zu=bessel(416+160*b,True)
 gl=zl**6; gu=zu**6
 der=bessel(416+160*a,False,True)
 e=(2*zu-(40+8*a)*der)
 J0+=ceil(gu*su*2*(1-a))
 chord2=2*(1-a)
 chord=isqrt(chord2.numerator*S*S//chord2.denominator)+1
 Jch+=up(gu*min(su,S//4)*chord,S)
 J1+=ceil(zu**5*su*e)
 if a>=F(4,5):K0+=floor(gl*min(sl,S//4)*2*(1-b))
 D0+=gl*sl;D1+=gu*su
 B0+=gl*min(sl,S//4);B1+=gu*min(su,S//4)
 if a>=F(4,5):Bh+=gl*min(sl,S//4)
lb,ub,hb=F(B0,D1),F(B1,D0),F(Bh,D1)
print('root full',float(lb),float(ub),'high and bad',float(hb))
for ang in (46,48):
 el,eh=expx(F(2*ang,n))
 dl=floor(S/eh);du=ceil(S/el)
 g=h=S; b0=b1=d0=d1=0
 for j in reversed(range(n)):
  a=F(2*j,n)-1;b=a+F(2,n)
  q=1-max(abs(a),abs(b))**2
  sl=isqrt(q.numerator*S*S//q.denominator)
  q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
  su=isqrt(q.numerator*S*S//q.denominator)+1
  d1+=h*su;b1+=h*min(su,S//4)
  g=g*dl//S;h=up(h*du,S)
  d0+=g*sl;b0+=g*min(sl,S//4)
 l,u=F(b0,d1),F(b1,d0)
 print('leaf at',ang,float(l),float(u))
 if ang==46:assert l>F(913,1000)
 if ang==48:assert u<F(923,1000)
assert hb>F(885,1000) and ub<F(891,1000)
pmin=F(885,1000)*(F(15,16)*F(913,1000))**6
pmax=F(891,1000)*(1-F(15,16)*(1-F(923,1000)))**6
print('actual W seven-star A bounds',float(pmin),float(pmax))
assert pmin>F(34,100) and pmax<F(58,100)

print("true W root d² up; leaf d² up; root bad and high d² low",*[float(q) for q in (F(J0,D0),F(J1,D0),F(K0,D1))])
print("actual upper root first chord on root-bad",float(F(Jch,D0)))
from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent/'verify_c15_native_pair_event_k2.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='e19976b1fe9b295bab9fe4a056d5bf8a4c1a40d5c06732beec3c4d0d51391f68'
en={};exec(compile(p.read_text(),p.name,'exec'),en)
root=(0,0,0)
special=[(c,a) for c in en['css'] for a in range(4) if a==0 or (a==1 and c[2:]==(0,0))]
Q0=sum(en['edge'](c,a,root,True) for c,a in en['active'])
N0=sum(en['edge'](c,a,root,True) for c,a in special)
assert Q0==F(5831324425765,605630340747)
assert N0==F(3284995066217,605630340747)
Q1=F(14755981689971,605630340747)-Q0
N1=F(6936963416263,605630340747)-N0
d0u,d1u,d0aL,d0raw=F(7633,100000),F(648,10000),F(5852,100000),F(21152,100000)
for bound,vv in ((d0u,F(J0,D0)),(d1u,F(J1,D0)),(d0raw,F(Jch,D0))): assert vv<bound
assert F(K0,D1)>d0aL
pm,um=F(348,1000),F(5684,10000);cm=1-um
leafL=F(15,16)*F(913,1000)
leafU=1-F(15,16)*(1-F(923,1000))
a0,a1,c0,c1=F(388,1000),F(432,1000),F(352,1000),F(388,1000)
a02,a12,c02,c12=F(14,100),F(187,1000),F(124,1000),F(151,1000)
assert pmin-F(1,10**30)>pm and pmax<um
assert d0raw*leafU**6/pm<a0
assert d0u*leafU**6/pm<a02
assert (d0u-d0aL*leafL**6)/cm < min(c02,c0*c0)
assert d1u/pm<min(a12,a1*a1)
assert d1u/cm<min(c12,c1*c1)
sq=F(283,200); assert sq*sq>2
w0=F(1,10)+F(102,1000)/F(776,1000)
w1=F(1,10)+F(279,10000)/F(776,1000)
for aa,bb,aa2,bb2,low,hi in ((a0,a1,a02,a12,46,9690),(c0,c1,c02,c12,55,9400)):
 h=27-sq*(Q0*aa+Q1*bb)/2
 L=F(20249,100000)*h-w0*aa2-6*w1*bb2
 assert sum(L**k/factorial(k) for k in range(30))>low
 M=2*sq*(N0*aa+N1*bb)
 at=(20-M)*(1-F(1,10**30)/pm)
 assert 11171*(1-at/50)<hi
over=(20+2*sq*(N0*a0+N1*a1))+40*F(1,10**30)/pm
assert over<F(334,10)
# even exact secant slope <.021 at maximum D=40
ln2hi=F(693147180560,10**12)
ll=40*F(17,200)*ln2hi**2
_,ev=expx(ll)
assert 1/ev>1-40*F(21,1000)
al=pm*46;au=um*F(142,100)*9690
cl=cm*55;cu=(1-pm)*F(142,100)*9400
assert al/(al+cu)>F(183,100000)
assert cl/(cl+au)>F(302,100000)
target=99*cl/(um*F(142,100))
assert F(2911)<target<F(2912)
assert 11171*(1-F(21,1000)*F(334,10))>target
print('PASS true seven-star favorable-root weighted odds and certified diagonal-only secant obstruction')
