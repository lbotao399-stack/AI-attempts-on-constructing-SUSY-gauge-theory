# Exact formal finite check of distinguished rail, one decoration per actual token,
# unchanged rare factor, and marked weight mask.
from itertools import product, combinations
from fractions import Fraction as F
n=0
for base in product(range(3),repeat=3):
    token_decs=[[(F(base[i]),F(i+1,3)),(F(1-base[i]),F(-i,5))] for i in range(3)]
    for chosen in product(*token_decs):
        j0=(F(1),F(0))
        for a,b in chosen:j0=(j0[0]*a,j0[0]*b+j0[1]*a)
        independent=sum(chosen[i][1]*__import__('math').prod(chosen[j][0] for j in range(3) if i!=j) for i in range(3))
        assert independent==j0[1]
        # Original rare/Sat/weight multipliers independent of the source.
        for r in (F(0),F(1,8),F(5,2)):
            assert r*j0[1]==sum(r*chosen[i][1]*__import__('math').prod(chosen[j][0] for j in range(3) if i!=j) for i in range(3))
            n+=1
# exact decoration-address counting: token uniqueness is preserved under mark identification
D=[(i,j) for i in range(3) for j in range(2)]
seen=set()
for k in range(1,4):
 for T in combinations(D,k):
    if len({i for i,j in T})!=k:continue
    for r in T:
       q=(r,tuple(t for t in T if t!=r))
       assert q not in seen
       seen.add(q)
print(n,'exact differentiated rail jets and',len(seen),'distinct marked decorated address inverses PASS')
