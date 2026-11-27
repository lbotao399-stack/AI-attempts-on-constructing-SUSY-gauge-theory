from itertools import product,combinations
from collections import Counter
N=18
def shift(x,i):
 p=list(x);p[i]=(p[i]+1)%N;return tuple(p)
def tree(x,i):
 a,b,c=x
 return (i==2 and c<N-1) or (i==1 and c==0 and b<N-1) or (i==0 and c==b==0 and a<N-1)
assert sum(tree(x,i) for x in product(range(N),repeat=3) for i in range(3))==N**3-1
roster=Counter()
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  n=4-sum(tree(v,k) for v,k in [(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)])
  roster[n]+=1
print(dict(roster))
