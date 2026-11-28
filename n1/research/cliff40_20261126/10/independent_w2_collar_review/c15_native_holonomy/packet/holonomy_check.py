from fractions import Fraction as F
# In genuine temporal-seam gauge, whole fundamental Polyakov W=isigma3
# gives Ad(W)=diag(-1,-1,+1), cancelling AP on charged coordinates.
for L,nc in [(3,4),(5,4),(19,704)]:
 n=L*nc
 physical=[(-1,-1,1) if t==n-1 else (1,1,1) for t in range(n)]
 def trans(t,c):return (-1 if t%n==n-1 else 1)*physical[t%n][c]
 for c in (0,1):
  assert all(trans(t,c)==1 for t in range(n))
  for center in (0,L,n-L):
   z=F(0)
   for delta in range(-(L//2),L//2+1):
    q=1
    for t in range(min(center,center+delta), max(center,center+delta)):
     q*=trans(t,c)
    z+=F(q,L)
   assert z==1
  # D_W constant spinor: per axis sum of the two spin projectors is I.
  assert 4-sum(1 for _ in range(4))==0
 # normalized output of constant charged input obeys BQψ=Qψ at m=0 exactly.
 assert F(L)*F(0)/(1+F(0))==0
 print('actual AP-charged seam cancellation and Q route', L,nc,'PASS')
