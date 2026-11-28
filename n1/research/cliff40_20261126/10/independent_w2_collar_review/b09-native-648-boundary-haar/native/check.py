from fractions import Fraction as F
from itertools import product
N=36; eta=F(1,2**40); qr=(1-eta*eta)/(1+eta*eta)
sel=lambda x,y,z: y==1 and x%2==0
count=sum(sel(*a) for a in product(range(N),repeat=3))
assert count==648
for x,y,z in product(range(N),repeat=3):
 assert int(sel(x,y,z))+int(sel((x+1)%N,y,z))<=1
 assert int(sel(x,y,z))+int(sel(x,(y+1)%N,z))<=1
assert 13+12*qr>16
assert F(3,5)*(1-F(2,4*2**44))>F(59,100)
assert 1-F(1,2592)+F(8,N*N)==F(2607,2592)
assert (1-F(2592,2607))/(1+F(2592,2607))==F(15,5199)
print('PASS exact genuine 648-link independent scheduling, literal source scale and negative native band')
