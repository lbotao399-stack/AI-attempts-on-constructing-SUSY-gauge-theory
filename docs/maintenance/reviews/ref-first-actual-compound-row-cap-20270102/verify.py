# Exact modular exponent and finite physical cell counting checks.
from itertools import product
n=0
for L in [3,5,7,9,11,15]:
 h=(L-1)//2
 for r in range(-h,h+1):
  for d in range(-4*L,4*L+1):
   q,rr=divmod(r+d+h,L);rr-=h
   assert r+d==rr+L*q and -h<=rr<=h
   assert abs(q)<=1+abs(d)/L
   # e^(ik(r+d)) == e^(ik rr+ip q).  In units of p/L and 2*pi/L,
   # first integer coefficient exact, second congruent modulo L.
   for l in range(-h,h+1):
    assert (l*(r+d)-l*rr)%L==0
    n+=1
for L in [3,5,7,9]:
 for M in [2,3,5]:
  for y in range(M):
   for z in range(-2*M,2*M+1):
    mid0=(y-z)%M
    mids=[];fines=[]
    for r in range(-(L-1)//2,(L-1)//2+1):
     mid=(L*mid0+r)%(L*M)
     mids.append(mid)
     for e in (0,1):
      x=(2*mid+1+e)%(2*L*M)
      assert (x+2*(L*z-r)-e)%(2*L*M)==(2*L*y+1)%(2*L*M)
      fines.append(x);n+=1
    assert len(set(mids))==L and len(set(fines))==2*L
print('PASS:',n,'exact finite phase and physical-index checks')
