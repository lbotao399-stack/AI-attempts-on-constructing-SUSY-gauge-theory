from fractions import Fraction as F
N=36; V=N**3; rho=F(2592,2593); chosen=((0,0,0),2)
path=((1,2,-1,-2),(2,-1,-2,1),(-1,-2,1,2),(-2,1,2,-1))
uses=0
for y in range(N):
 for z in range(N):
  for p in path:
   x=[0,y,z]; seen=[]
   for a in p:
    j=abs(a)
    if a<0: x[j]=(x[j]-1)%N
    seen.append((tuple(x),j))
    if a>0: x[j]=(x[j]+1)%N
   uses+=chosen in seen
assert uses==8
# e>2 and beta>32; e_bound for 2^20 exp(-4beta) <=2^-108.
en=F(8,V*2**108)
assert 2*V*rho**9*(F(1,2593)-en)>35
assert 4*1547934105600*3>32
print('PASS exact 8 actual N36 clover leaf flips; strict nonstatic centre-fibre zero-momentum margin >35')
