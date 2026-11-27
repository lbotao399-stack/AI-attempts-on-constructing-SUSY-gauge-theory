from count import *
from collections import defaultdict
def candidates(ax,t):
 return lambda x,j:j==ax and not tree(x,j) and sum(x[i] for i in range(3) if i!=ax)%2==t
def calc(active):
 tab=Counter();terms=defaultdict(Counter)
 for x in product(range(N),repeat=3):
  for i,j in combinations(range(3),2):
   ls=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
   n=4-sum(tree(v,k) for v,k in ls)
   a=[(v,k) for v,k in ls if active(v,k)]
   assert len(a)<=1
   if a:terms[a[0]][n-1]+=1
   else:tab[n]+=1
 assert all(sum(p.values())==4 for p in terms.values())
 return tab,Counter(tuple(sorted(p.items())) for p in terms.values()),len(terms)
if __name__=='__main__':
 import mpmath as mp
 z=lambda w:2*mp.besseli(1,w)/w
 A=lambda w:mp.besseli(2,w)/mp.besseli(1,w)
 for ax in range(3):
  for t in range(2):
   T,S,R=calc(candidates(ax,t))
   def trial(k):
    a=A(k); D=k*a-mp.log(z(k))
    return (8*sum(n*a**j for j,n in T.items())-(2*N**3+1-R)*D+sum(n*mp.log(z(8*sum(c*a**j for j,c in row))) for row,n in S.items()))/(3*N**3)
   print(ax,t,T,S,R,max((float(trial(k)),k) for k in range(15,46)))
