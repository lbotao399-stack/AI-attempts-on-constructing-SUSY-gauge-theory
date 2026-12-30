from itertools import product
from collections import Counter
counts=Counter()
for N in range(1,5):
 n=2*N
 sites=list(product(range(n),repeat=4))
 coarse=list(product(range(N),repeat=4))
 def add(x,i):return tuple((a+(j==i))%n for j,a in enumerate(x))
 def root(x):return tuple(2*a+1 for a in x)
 R={(root(x),i) for x in coarse for i in range(4)}
 second={(add(root(x),i),i) for x in coarse for i in range(4)}
 assert not (R&second)
 for k in range(4):
  bad=add(root((0,0,0,0)),k)
  assert not all(a%2 for a in bad)
  # Exact central SU(2) ±I field, U(s,mu)=t(s)t(s+mu)^-1.
  def t(s):return -1 if s==bad else 1
  def U(s,i):return t(s)*t(add(s,i))
  def P(s,i,j):return U(s,i)*U(add(s,i),j)*U(s,j)*U(add(s,j),i) # inverse itself for ±I
  assert U(root((0,0,0,0)),k)==-1
  assert (root((0,0,0,0)),k) not in second
  assert abs(U(root((0,0,0,0)),k)-1)==2
  for x in coarse:
   for i in range(4):
    assert U(root(x),i)*U(add(root(x),i),i)==1
    counts['coarse_links']+=1
  traces=Counter()
  for s in sites:
   for i in range(4):
    for j in range(i+1,4):
     assert P(s,i,j)==1
     traces[2*P(s,i,j)]+=1
     counts['plaquettes']+=1
  assert traces=={2:6*(2*N)**4}
  for s in sites:
   for i in range(4):
    assert t(s)*U(s,i)*t(add(s,i))==1
    counts['gaugefixed_links']+=1
  counts['pure_gauge_fields']+=1
print(dict(counts))
print("exact Wilson product each field: [exp(beta)*c(1)]^[6*(2N)^4] > 0; coarse V=1; held first link=-I, ||U-I||=2")
