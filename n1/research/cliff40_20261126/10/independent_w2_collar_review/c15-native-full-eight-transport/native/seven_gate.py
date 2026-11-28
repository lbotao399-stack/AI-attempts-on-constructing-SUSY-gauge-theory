from fractions import Fraction as F
from math import comb,isqrt
def sh(x):
 n,d=x.numerator,x.denominator
 return F(isqrt(n*10**60//d)+1,10**30)
def sl(x):return sh(x)-F(1,10**30)
def moments(j):
 n=145
 c=F(1)
 for k in range(j): c*=F(2*k+3,2*k+4)
 raw=c
 term=F(1)
 for i in range(1,n+1):
  term*=F(48**2,2*i*(2*i-1))
  c*=F(2*i-1,2*(i+j+1));raw+=term*c
 t=term*F(48**2,(2*n+2)*(2*n+1))/(1-F(48**2,(2*n+4)*(2*n+3)))
 return raw,raw+t
def envelope(p,k,m):
 n=12-p;r=2*k
 return sum(comb(j+p-1,p-1)*k**j*m[j+p] for j in range(n))+k**n*m[12]*sum(comb(n+p-1,p-1-h)*r**h/(1-r)**(h+1) for h in range(p))
def fill(m):
 for j in range(3,12,2):m[j]=sh(m[j-1]*m[j+1])
 return m
old=[F(v) for v in ['.1244279180','.0126219762','.00175370788','.000306512117','.000064066672','.000015486145']]
md=fill({2*j:3*4**j*F('1.00925')*old[j-1] for j in range(1,7)})
m0=moments(0)[0]
mg=fill({2*j:2*4**j*F('1.13')*moments(j)[1]/m0 for j in range(1,7)})
print('mg',[(j,float(mg[j])) for j in sorted(mg)])
wd=F(2)/(1-2*F('.309'))
kg=F('.276');cross=F('.024')
k=kg+cross**2*wd
wg=F(2)/(1-2*kg)
x=wg*wd*cross**2
q=wg*wd*F('.0816')**2/(1-x)
def expo(t):
 assert 0<=t<1
 return sum(t**j/F(__import__('math').factorial(j)) for j in range(13))+t**13/(F(__import__('math').factorial(13))*(1-t/14))
R=expo(q)
ki=[F('.00182'),F('.0247'),F('.00551')]
fi=[F('.229'),F('.0165'),F('.0247')]
P=F(2)/(1-2*F('.303'))
oldM=fill({2*j:4**j*F('1.00925')*old[j-1] for j in range(1,7)})
W4=sh(sh(envelope(4,F('.303'),oldM)))
C=[[F(0),F('.00053'),F('.00370')],[F('.00053'),F(0),F('.00311')],[F('.00370'),F('.00311'),F(0)]]
zs=[W4*t for t in fi]
for j in range(6):
 zs=[W4*fi[i]+P*sum(C[i][t]*zs[t] for t in range(3)) for i in range(3)]
tail=max(sum(P*C[i][t] for t in range(3)) for i in range(3))
add=max(W4*t for t in fi)*tail**7/(1-tail)
f=F('.01382')+sum(ki[i]*(zs[i]+add) for i in range(3))
a=envelope(2,k,mg)
print('R D/G, K cap, actual F4, W² sum-bound', [float(v) for v in (R,k,f,a)])
for rg in [F(1),F('1.001'),F('1.03')]:
 eps=f*f*sh(R*rg*a)
 pp=sl(F('6.26967e-8')/(R*rg))-sh(F(5,4))*eps
 print('direct conservative sqrt positive, odd charge',float(pp),float(eps/2))
for t0 in [F('.45'),F('.5'),F('.55'),F('.6'),F('.65'),F('.7')]:
 ws=t0/(1-kg*t0); xc=ws*wd*cross**2
 rc=expo(ws*wd*F('.0816')**2/(1-xc))
 eps=f*f*t0/(1-k*t0)*sh(rc)
 pp=sl(F('6.26967e-8')/rc)-sh(F(5,4))*eps
 print('capped fixed pair',float(t0),float(rc),float(eps),float(pp),float(pp**2-eps**2/4))
assert k<F('.280') and R<F('1.18')
eps1=(f-F('.01382')+F('.00978'))**2*sh(R*a/2)
pp1=sl(F('6.26967e-8')/R)-sh(F(5,4))*eps1
assert pp1>0 and pp1**2-eps1**2/4>F('1.91e-8')
assert eps1/4<F('1.958e-5')

print('full single e7/e8 reflection-breaking pressure lower',float(pp1**2-eps1**2/4), 'abs U RMS',float(eps1/4))
t0=F('.55');ws=t0/(1-kg*t0)
rc=expo(ws*wd*F('.0816')**2/(1-ws*wd*cross**2))
eps=f*f*t0/(1-k*t0)*sh(rc)
pp=sl(F('6.26967e-8')/rc)-sh(F(5,4))*eps
assert pp>0 and pp**2-eps**2/4>F('2.81e-9')
assert eps/4<F('3.554e-5')

print('both .55-capped pressure lower',float(pp**2-eps**2/4), 'U absolute RMS',float(eps/4))
xg=wg**2*F('.02')**2
assert expo(8*xg/(1-xg))<F('1.07')
print('isolated G1G2 Pf normalized RN',float(expo(8*xg/(1-xg))))
