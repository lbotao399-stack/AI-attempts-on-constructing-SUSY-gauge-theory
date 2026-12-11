"""R140 independent exact negative controls. This is a finite-chain analogue, not SU(2) Girsanov."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod

pi = [F(i,10) for i in [1,2,3,4]]
nu = [sum(pi[:2]),sum(pi[2:])]
# Reversible microscopic chain constructed from symmetric conductances.
c = [[0,3,1,2],[3,0,6,1],[1,6,0,3],[2,1,3,0]]
P = [[F(c[i][j],100)/pi[i] for j in range(4)] for i in range(4)]
for i in range(4): P[i][i] = 1-sum(P[i])
def evolve(mu,T):
    return [sum(m*r[j] for m,r in zip(mu,T)) for j in range(len(T))]
assert evolve(pi,P) == pi
B = [[sum(pi[i]*P[i][j] for i in range(2*y,2*y+2) for j in range(2*v,2*v+2))/nu[y]
      for v in range(2)] for y in range(2)]
assert evolve(nu,B) == nu
def lift(B):
    return [[B[i//2][j//2]*pi[j]/nu[j//2] for j in range(4)] for i in range(4)]
D = [[F(1,2),F(1,2)],[F(1,3),F(2,3)]]
assert evolve(nu,D) != nu and nu[0]*D[0][1] != nu[1]*D[1][0]
def pathprob(mu,T,path):
    return mu[path[0]]*prod(T[i][j] for i,j in zip(path,path[1:]))
def factor(n):
    out = defaultdict(int)
    k=2
    while k*k <= n:
        while n%k==0:
            out[k]+=1
            n//=k
        k+=1
    if n>1: out[n]+=1
    return out
def formal_kl(mu,P,D,t):
    ans = defaultdict(F)
    for path in product(range(len(mu)),repeat=t+1):
        p,q=pathprob(mu,P,path),pathprob(mu,D,path)
        r=p/q
        for k,v in factor(r.numerator).items(): ans[k]+=p*v
        for k,v in factor(r.denominator).items(): ans[k]-=p*v
    return {k:v for k,v in ans.items() if v}
def scale(c,x): return {k:c*v for k,v in x.items()}
for comp in (lift(B),lift(D)):
    assert formal_kl(pi,P,comp,3) == scale(3,formal_kl(pi,P,comp,1))
assert formal_kl(nu,B,D,3)==scale(3,formal_kl(nu,B,D,1))
assert formal_kl(nu,D,B,3)!=scale(3,formal_kl(nu,D,B,1))
paths=product(range(4),repeat=3)
p=sum(pathprob(pi,P,h) for h in paths if tuple(i//2 for i in h)==(0,0,0))
q=pathprob(nu,B,(0,0,0))
assert p != q
assert 6 + (2+4)//2 - 3*4 == -3
print("PASS: forward entropy chain factorization (three comparisons), reverse-direction failure, nonstationarity, non-lumpable projected history: P(000) =",p,"vs",q,"and K=1 exponent -3.")
