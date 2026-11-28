from fractions import Fraction as Q
N=36; V=N**4; b=1+Q(1,2592)
rzero=((b**N-1)/(b**N+1))**2
rwin=((b**N-1)**2+2*b**N*Q(1,2**17))/(b**N+1)**2
assert N*b**(N-1)/(b**N+1)<19
assert rwin<Q(1,2**14) and rzero**2*2592<Q(1,2**17)
assert Q(2592,2**28)<Q(1,2**16)
delta=Q(1,2**45)
assert 12*V*2592*16*delta<Q(1,16)
assert 2**45*48*V*delta**2<Q(1,2)
# Exact companion resultant identity at rational x for roots of z^N+sign.
# If r+r^-1=2x, product of (r-z)(r^-1-z) over q roots:
def T(n,x):
 a,b=Q(1),x
 for _ in range(n):a,b=b,2*x*b-a
 return a
for r in (Q(7,6),Q(1,3),b):
 x=(r+1/r)/2
 for ap in (-1,1):
  resultant=(r**N+ap)*(r**-N+ap)
  assert resultant==2*ap*(T(N,x)+ap)
print(f'window upper r0={float(rwin):.16g}; exact cancellation normalized Pf-inverse upper {float(rzero**2*2592):.16g}')
print('actual phase family cofactor <=19^4 lambda^3; native 2^-45-link caps window cofactor <2^-15')
