from itertools import permutations, product
from fractions import Fraction as F
def parity(p):
 return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
G=[(p,s) for p in permutations(range(3)) for s in product((-1,1),repeat=3) if s[0]*s[1]*s[2]==parity(p)]
assert len(G)==24
for p,s in G:
 for a in range(3):
  b,c=(a+1)%3,(a+2)%3
  orient=1 if (p[b]+1)%3==p[c] else -1
  bivector_sign=s[b]*s[c]*orient
  clover_sign=s[b]*s[c]*orient
  assert bivector_sign==s[a] and bivector_sign*clover_sign==1
  assert s[a]*s[a]==1
M=[[1,2,4],[5,8,10],[20,30,40]]
A=[[sum(F(M[p[a]][p[b]],24) for p,_ in G) for b in range(3)] for a in range(3)]
diag=F(sum(M[i][i] for i in range(3)),3)
off=F(sum(M[i][j] for i in range(3) for j in range(3) if i!=j),6)
assert A==[[diag if a==b else off for b in range(3)] for a in range(3)]
for contrast in ((1,-1,0),(1,1,-2)):
 assert sum(A[a][b]*contrast[b] for a in range(3) for b in range(3))==0
 assert sum(A[a][b]*contrast[a] for a in range(3) for b in range(3))==0
assert sum(map(sum,A))==3*diag+6*off!=3*diag
print('PASS all 24 proper cubic elements; 72 original plane signs; two exact null contrasts, offdiagonal survives')
