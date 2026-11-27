from fractions import Fraction as Q
from math import factorial
def series(x,n=None,N=160):
 a=Q(1) if n is None else (x/2)**n/factorial(n); s=a
 for j in range(1,N+1):
  a*=x/j if n is None else x*x/(4*j*(n+j));s+=a
 r=x/(N+1) if n is None else x*x/(4*(N+1)*(n+N+1))
 rn=x/(N+2) if n is None else x*x/(4*(N+2)*(n+N+2))
 return s,s+a*r/(1-rn)
e4=series(Q(4))[0];w0=Q('0.0335356233231745')
assert w0<series(Q(8),1)[0]/4/series(Q(8))[1]
pi=Q('3.14159')
A=2/(8*pi*e4)
assert (Q(10,9))**11*Q(4,10)**2<1 # both relevant monotone for L>=8
for N in (44,64,84,104,124,134,144,164):
 ell=(N+1)//5
 u=series(Q(8),ell+1)[1]/series(Q(8),1)[0]
 gamma=8*A/w0*125*(ell+1)**11*u*u
 theta=200*gamma
 out=2095*theta
 print('marked highest-weight N',N,'one replaced gap Schatten cap',float(theta),'fixed site spin tail / ||B||',float(out),
 'raw all-site/spin conservative',float(out*216*4*74))
 if N==144:
  assert gamma<Q('2.534e-16')
  assert out<Q('1.062e-10')
  assert out*216*4*74<Q('6.8e-6')
assert Q(74)**2>5376
assert Q(700,1)**6 > Q(2)**6*(12*6*8**2*7)**3*54
assert 74+700+726+595==2095
