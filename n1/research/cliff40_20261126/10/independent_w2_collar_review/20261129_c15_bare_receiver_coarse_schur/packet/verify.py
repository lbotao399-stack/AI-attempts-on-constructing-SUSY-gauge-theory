from fractions import Fraction as F
from itertools import product
L=3;b=F(1);R=4*(L-1);q=12;g=F(1,54)-F(1,64)
assert g==F(5,1728);H=8+b*R;t=1+min(F(1,2*R),g/(4*H));s=1+(t-1)/2
assert t==1+F(5,110592)
norm=8*(t-1)+b*(t**R-1)
assert norm<g/2 and 2*H*(t-1)==g/2
BL=list(product(range(L),repeat=4));d=lambda a,b:sum(abs(x-y) for x,y in zip(a,b))
assert len(BL)==81 and max(d(x,y) for x in BL for y in BL)==R
assert len(BL)*F(1,L**4)==1
assert len(BL)**2*F(2,L**4)==162
edge0=(0,0,0,0);edge1=(1,0,0,0)
de=lambda i:min(d(i,edge0),d(i,edge1))
pair=sum(s**(de(x)+de(y))*F(2,L**4) for x in BL for y in BL)
assert pair <= 2*L**4*s**(2*R)
r=s/t
for N in (3,6,9,12,30):
 finite=sum(r**min(i,N-i) for i in range(N))
 assert finite < (1+r)/(1-r)
for x,y in product(BL, repeat=2):
 assert de(x)<=d(x,y)+de(y)
B_squared=F(4,g*g)*q*((1+r)/(1-r))**4
assert B_squared>0
print("N15 constants",str(g),str(t),str(s),"perturb/gap",float(norm/g))
print("volume-free B^2",float(B_squared),"Q perturb exact bare envelope",float(pair))
print("verified 6,561 pairs, shell bounds for 5 torus side lengths, rational constants")

for x,y in product(BL, repeat=2):
 for X,Y in ((0,0),(0,1),(0,2),(2,0)):
  N=L*3
  dist=lambda a,b:min(abs(a-b),N-abs(a-b))
  cdist=dist(L*X,L*Y)
  fx=(L*X+x[0]-1)%N
  fy=(L*Y+y[0]-1)%N
  assert cdist<=R+dist(fx,fy)+sum(abs(x[i]-y[i]) for i in range(1,4))
assert F(1,L**2)*(L**4)*F(1,L**2)==1
print("verified first coarse Schur weight inequality in 26,244 periodic block pairs")

