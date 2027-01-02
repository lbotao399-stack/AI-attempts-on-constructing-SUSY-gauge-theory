from itertools import product
n=0;faces=0
for L,M in product((1,3,5,7),(1,2,3,4)):
 N=L*M
 for cut in range(N):
  origin=2*cut+3-2*((L-1)//2)
  def parent(x):
   k=((x+2*N-1)//2)%N
   raw=(k-cut-1)%N
   return ((raw+(L-1)//2)//L)%M
  def residue(x):
   k=((x+2*N-1)//2)%N
   raw=(k-cut-1)%N
   return 2*((raw+(L-1)//2)%L)+(x+2*N-1)%2
  for x,y in product(range(2*N),repeat=2):
   assert (origin+2*L*parent(x)+residue(x)-x)%(2*N)==0
   assert 0<=residue(x)<2*L
   d=min((x-y)%(2*N),(y-x)%(2*N))
   dc=min((parent(x)-parent(y))%M,(parent(y)-parent(x))%M)
   assert dc<=d//(2*L)+1
   assert dc<=(d+2*L-1)//(2*L)
   if d<=1:assert dc<=1;faces+=1
   n+=1
print(f'actual cut/residue forward parent pairs {n}; near-face adjacency {faces}')
from fractions import Fraction as F
# Choose E=log 4, chi=1/2. Evaluate exact exp(-E)=1/4 and
# exp(-chi E)=1/2; naive outside multiplier is -3/8.
assert F(1,2)-1==F(-1,2)
assert F(1,2)*(F(1,4)-1)==F(-3,8)
assert F(-1,2)!=F(-3,8)
# Signed physical storage map: negative axes read predecessor
# of the oriented starting point, compare both endpoint sets.
nr=0
from itertools import permutations
for n0 in (2,3,5,8):
 for perm in permutations(range(4)):
  for signs in product((-1,1),repeat=4):
   for i in range(4):
    p=(1,0,2,3)
    x=[0]*4
    for j in range(4):x[perm[j]]=signs[j]*p[j]%n0
    y=x.copy();y[perm[i]]=(y[perm[i]]+signs[i])%n0
    read=x if signs[i]==1 else y
    end=read.copy();end[perm[i]]=(end[perm[i]]+1)%n0
    assert {tuple(read),tuple(end)}=={tuple(x),tuple(y)}
    nr+=1
print(f'protected exponent transition exact != outside multiplier; signed stored reads {nr}')
