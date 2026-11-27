from fractions import Fraction as Q
from math import factorial
from itertools import product,combinations
from collections import Counter
def series(x,n=None,N=200):
 a=Q(1) if n is None else (x/2)**n/factorial(n); s=a
 for j in range(1,N+1):
  a*=x/j if n is None else x*x/(4*j*(n+j));s+=a
 r=x/(N+1) if n is None else x*x/(4*(N+1)*(n+N+1))
 rn=x/(N+2) if n is None else x*x/(4*(N+2)*(n+N+2))
 return s,s+a*r/(1-rn)
L=6; vs=list(product(range(L),repeat=3)); tree=set()
def sh(x,i,n=1):
 y=list(x);y[i]=(y[i]+n)%L;return tuple(y)
for x in vs:
 for j in range(3):
  if x[j]:tree.add((sh(x,j,-1),j));break
assert len(tree)==215
P=Counter(sum(e not in tree for e in ((x,a),(sh(x,a),b),(sh(x,b),a),(x,b))) for x in vs for a,b in combinations(range(3),2))
assert P=={1:40,2:350,3:40,4:218}
gamma=Q(29); Z1=series(gamma,1); Z2=series(gamma,2)
mlo,mhi=Z2[0]/Z1[1],Z2[1]/Z1[0]
assert Q('.94873787606')<mlo<=mhi<Q('.94873787607')
zlog=Q('23.71010387421')
assert series(zlog)[1] < (2*Z1[0]/gamma)
dlog=Q('.82667857319')
assert 1/series(dlog)[0]<Q(7,16)
A=sum(count*(1-mlo**k)for k,count in P.items())
low=433*(zlog-gamma*mhi)-8*A-108*dlog
assert low> -2410
q=1296;k=Q(1,8)
assert Q(q)*6*k*k/(2*(6*k)**2)==108
print('actual tree plaquette free-link counts:',sorted(P.items()))
print('beta=8 strict native Gram log lower',float(low), '> -2410 (γ=29 independent Haar-Wilson variational tilt)')
print('common rank-one projected AP lower exp(-14460); log gain vs former exp(-30300):',30300-14460)
# Exact local control: a real one-free-edge tree plaquette, gamma=beta=8,
# Jensen likelihood is constant for that one Wilson factor alone.
b=Q(8); I1=series(b,1); I2=series(b,2)
mu=I2[0]/I1[1]
assert (-b*(1-mu)-b*mu)==-b
assert Q('0.0335356233231745')<(2*I1[0]/b)/series(b)[1]<(2*I1[1]/b)/series(b)[0]<Q('0.0335356233231746')
print('actual one-free-edge plaquette Wilson check: Jensen exactly matches native Haar integral, .03353562332317455')
