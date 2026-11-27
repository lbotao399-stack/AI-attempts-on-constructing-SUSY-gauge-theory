from fractions import Fraction as Q
from itertools import permutations,product

def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return (-1)**sum(x>y for i,x in enumerate((a,b,c)) for y in (a,b,c)[i+1:])
R=[tuple(tuple(s[i]*int(p[i]==j) for j in range(3)) for i in range(3))
   for p in permutations(range(3)) for s in product((-1,1),repeat=3)
   if s[0]*s[1]*s[2]*eps(*p)==1]
assert len(set(R))==24
for i,j,u,v in product(range(3),repeat=4):
    assert Q(sum(r[i][u]*r[j][v] for r in R),24)==Q(int(i==j and u==v),3)
for i,j,k,u,v,w in product(range(3),repeat=6):
    assert Q(sum(r[i][u]*r[j][v]*r[k][w] for r in R),24)==Q(eps(i,j,k)*eps(u,v,w),6)
p=[Q(1,3),Q(2,3)]; h=[Q(1),Q(3)]; J=[-Q(1,6),Q(1,6)]
mean=lambda x:sum(u*v for u,v in zip(p,x))
cov=mean([a*b for a,b in zip(h,J)])-mean(h)*mean(J)
assert cov==Q(4,27) and cov<=Q(1,6)
print('PASS all 81 quadratic and 729 cubic rotation moments; algebra fixture covariance',cov)
