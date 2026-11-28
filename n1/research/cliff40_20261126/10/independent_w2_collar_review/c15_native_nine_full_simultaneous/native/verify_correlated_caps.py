from pathlib import Path
p=Path('collar_reference.py')
exec(compile(p.read_text().split('for d in')[0],str(p),'exec'))
from itertools import product,combinations
from math import factorial
edges=[((0,1,0,0),1),((3,4,3,3),1),((3,4,2,3),1),((3,4,4,3),1),((3,3,4,5),2),((3,3,1,1),2),((0,3,1,3),2),((5,3,1,3),2)]
def sh(x,i):return tuple((t+int(j==i))%6 for j,t in enumerate(x))
ends={v for x,a in edges for v in (x,sh(x,a))}
assert len(ends)==16 and all(x[a]%3==1 for x,a in edges)
live=set(edges); fs=[set() for _ in edges]
nonflat={((0,1,0,0),2),((1,0,0,0),0),((0,1,1,0),1)}
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  E={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  for j,e in enumerate(edges):
   if e in E:
    fs[j].add((x,a,b))
    if j:
     assert not (E-live)&nonflat
     assert all(k!=0 or y[0]!=1 for y,k in E-live)
assert list(map(len,fs))==[6]*8
assert all(not fs[i]&fs[j] for i,j in combinations(range(8),2) if (i,j) not in [(1,2),(1,3),(6,7)])
assert len(fs[1]&fs[2])==len(fs[1]&fs[3])==len(fs[6]&fs[7])==1

def fourth(a,d):
 n=12000; result=F(0)
 for j in range(n):
  x=F(a-d)+F(2*d*j,n); y=x+F(2*d,n)
  w=(x*x+a*a-d*d)**2/(4*a*a*y*y)
  assert w>F('.749')
  k=8*x
  # all three remaining terms positive; drop negative 4A/k in the final one.
  top=(1-w)**2+(1-w)*(12*w-2)/k+(48*w*w-36*w+3)/k**2
  result=max(result,top)
 return result
# Derivative in c^2 is affine. At .749 and 1 it is negative for
# k>=16, A>=.9, so replacement by lower cell cosine is valid.
for w in [F('.749'),F(1)]:
 assert 14-24*w<0
 assert (14-24*w)*F('.9')+(96*w-36)/16<0
fc,fl=fourth(4,2),fourth(5,1)
print('true conditional Wilson fourth-angular factors',float(fc),float(fl))
def expu(x,m=20):
 assert 0<=x<1
 return sum(x**j/factorial(j) for j in range(m))+x**m/factorial(m)/(1-x/(m+1))
def phi(c):
 K=F('.0123')+2*c*c/(1-2*F('.066'))
 l=4*(2*K)/(1-2*K)
 return expu(2*l)
# ||D|| = 2 sqrt(1-q_real²). A deterministic target-measure bound,
# not Jensen on independently sampled angles or sqrt of wrong moment.
m4=16*(fc*phi(F('.056'))+2*fl*phi(F('.046')))
sg=sqrt_bounds(sqrt_bounds(m4)[1])[1]
ss=sqrt_bounds(F(1,4)*phi(F('.008')))[1]
print('RMS operator D_g and D5/D6 bounds',float(sg),float(ss))
# Sequential native projected Schur groups e1->g->e5->e6.
A=F('.04');K=F('.0581');bA=F('.15');tA=F('.11');bG=F('.00984');tG=F('.00979')
c=F('.000485');d=F('.000470');a5=F('.0011');a6=F('.00112');g5=F('.0055');g6=F('.0056');f56=F('.00273')
h=2/(1-2*A);Kg=K+d*c*h;Bg=bG+bA*h*c;Tg=tG+d*h*tA
ug=Bg*Tg/(1-2*Kg)*sg
hg=2/(1-2*Kg)
def nxt(a,cross,bb,tt):
 Kgi=cross+d*h*a;Kig=cross+a*h*c
 Bi=bb+bA*h*a+Bg*hg*Kgi
 Ti=tt+a*h*tA+Kig*hg*Tg
 Ki=F('.0123')+a*a*h+Kig*hg*Kgi
 return Bi,Ti,Ki,Kgi,Kig
B5,T5,K5,Kg5,K5g=nxt(a5,g5,F('.00684'),F('.0053'))
B6,T6,K6,Kg6,K6g=nxt(a6,g6,F('.0069'),F('.0053'))
u5=B5*T5/(1-2*K5)*ss
K56=f56+a5*h*a6+K5g*hg*Kg6;K65=f56+a6*h*a5+K6g*hg*Kg5
h5=2/(1-2*K5)
B6+=B5*h5*K56;T6+=K65*h5*T5;K6+=K65*h5*K56
u6=B6*T6/(1-2*K6)*ss
u=ug+u5+u6
# Original residual group after e1, used only to bound the added pair.
C=F('.059'); oldSourceB=F('.014'); oldSourceT=F('.013')
# Concatenate actual B/T of g,5,6 in orthogonal endpoint spaces.
assert bG*bG+F('.00684')**2+F('.0069')**2<oldSourceB**2
assert tG*tG+2*F('.0053')**2<oldSourceT**2
a0=F('.00165');cx=F('.00195');cy=F('.00653');dh0=F('.0454')
C1=C+a0*a0*h
Brest=oldSourceB+bA*h*a0;Trest=oldSourceT+tA*h*a0
Bnew=F('.00929')+bA*h*cx;Tnew=F('.008')+tA*h*cx
Kh=dh0+cx*cx*h;newcross=cy+a0*h*cx
inv=2/(1-2*C1)
Bnew+=Brest*inv*newcross;Tnew+=Trest*inv*newcross;Kh+=newcross*inv*newcross
# Original e1 vs actual joint rest. q7,q8 are same true caps about I, err no tail.
Cfull=F('.066')
cFull=F('.00256')
assert a0*a0+cx*cx<cFull*cFull
j=4*cFull**2/((1-2*A)*(1-2*Cfull)); b=6*j/(1-j); B=1/(1-2*b)
T=Z*B
for delta in [F('.07'),F('.09'),F('.10'),F('.11'),F('.12'),F('.13')]:
 shift=2*delta*Bnew*Tnew/(1-2*delta*Kh)
 dotu=u+shift
 def tr(x,err):
  return max(F(0),sqrt_bounds(x[0])[0]-err*B)**2/T,(sqrt_bounds(x[1])[1]+err*B)**2*T
 p=tr(P,F(1415,1000)*dotu);v=tr(V,dotu);n=tr((Q[0]-N0**2,Q[1]),dotu)
 lo=(1-odd*odd)*p[0]+v[0]-n[1];hi=p[1]+v[1]-n[0]
 print('native correlated release',float(delta),'new source shift',float(shift),'native observed bound',float(lo),float(hi),'original source',float(u),'log cross',float(b))
assert F('-3.312e-6')<lo<hi<F('-1.37e-8')
# Actual pair cap incidence v5/0 temporal shared plaquette, fixed two edges I.
assert fs[6]&fs[7]=={((5,3,1,3),0,2)}
# Whole h-angle base conditional, normalized mass bound (not ambient exterior mass).
radius=F('.13')
assert 2*F('.99')**2/(3*F(22,7))>F('.2')
# sqrt(2/pi)/40^(3/2)<.0032 using pi>3.14.
assert F(2,1)/F('3.14')/40**3<F('.0032')**2
ell=F('.0454')+2*F('.00653')**2/(1-2*F('.059'))
pft=8*(2*ell)/(1-2*ell)
def expBound(x,n=45):
 return sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1))
assert expBound(56*radius**2)<F('2.58')
assert expBound(2*pft)<F('4.98')
mass=(F('.2')*radius**3/F('.0032'))**2/F('2.58')/F('4.98')/Z
assert mass>F('.0014')
print('actual observed correlated pair cap conditional mass >',float(mass))
