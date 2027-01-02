from itertools import product
from collections import Counter
n=0
for L in (3,5,7):
 for J in (1,2,3):
  a=Counter(sum(d)-J*(L-1)//2 for d in product(range(L),repeat=J))
  assert all(a[k]==a[-k] for k in a)
  n+=len(a)
 for M in (4,8,16):
  N=L*M
  for k in range(M):
   # integer 2p = 2k+1
   p=2*k+1; r=lambda x:(L*p-x)%N
   rf=lambda z:(2*L*p+2-z)%(2*N)
   for x in range(N):
    assert rf(2*x+1)==2*r(x)+1
    assert rf((2*x+2)%(2*N))==(2*r((x+1)%N)+2)%(2*N)
    # old x->x+1 MID reversed traverses actual two links from reflected endpoint
    assert (rf((2*x+3)%(2*N))+2)%(2*N)==rf(2*x+1)
    n+=3
print(n,'exact centered offset multiplicities and hard2 reflected stored endpoint/midpoint diagnostics; PASS')
