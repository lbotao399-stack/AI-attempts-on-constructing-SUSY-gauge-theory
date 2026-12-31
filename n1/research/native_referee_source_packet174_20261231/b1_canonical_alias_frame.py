from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter

def coef(vals,mu):
    m=len(vals);s=F(0)
    for p in permutations(range(m)):
        j=p.index(mu)
        v=F(1)
        for i in p[:j]:v*=vals[i]
        s+=(1-vals[mu])*v
        # second term only last
        if j==m-1:s+=v*vals[mu]
    return s/F(__import__('math').factorial(m))
ncheck=0
for L in [3,9,27,81]:
    for J in [4,6,9]:
        n=(2*J+6)*L+1
        counts=Counter(k%L for k in range(-(n//2),n//2+1))
        assert counts[0]==2*J+7
        assert all(counts[k]==2*J+6 for k in range(1,L))
        # Sum for each nontrivial L-root character exactly 1/n
        for m in range(1,5):
            vals=[F(1,n)]*m
            for mu in range(m):
                assert coef(vals,mu)==F(1,m)
                ncheck+=1
# General unequal patch alias means may not match row 1/m
assert coef([F(0),F(1,3)],0)==F(2,3)
assert coef([F(0),F(1,3)],1)==F(1,3)
print("PASS",ncheck,"exact canonical frame coefficient identities and unequal-v failure")
