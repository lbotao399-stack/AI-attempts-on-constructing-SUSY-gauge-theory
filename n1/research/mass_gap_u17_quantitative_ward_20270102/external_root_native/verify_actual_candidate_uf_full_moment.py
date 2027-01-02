"""Exact current candidate scalar ordinary-moment H trace reduction."""
from itertools import permutations,product,combinations
from fractions import Fraction as F
planes=list(combinations(range(4),2))
H=list(product(permutations(range(4)),product((1,-1),repeat=4)))
def m(h,p,t):
    if p is None:return 0
    perm,eps=h; i,j=p; a,b=perm[i],perm[j]
    return eps[i]*eps[j] if (a,b)==t else -eps[i]*eps[j] if (b,a)==t else 0
n=0
for p in [None]+planes:
    for q in [None]+planes:
        for t in planes:
            for u in planes:
                avg=F(sum(m(h,p,t)*m(h,q,u) for h in H),len(H))
                want=F(1,6) if p is not None and p==q and t==u else F(0)
                assert avg==want
                n+=1
print(f'{n} exact current scalar moment H pair diagnostics PASS, incl winding-zero and cross-plane tests.')
U=5; ps=[None]+planes; total=F(0); reduced=F(0)
for u in range(U):
    for pnum,p in enumerate(ps):
        for qnum,q in enumerate(ps):
            for s1,s2 in product((1,-1),repeat=2):
                B=[F((u+2)*(pnum+3)*(c+1)-(qnum+2)*s1+s2+
                     s1*s2*(pnum+u+c+1),17) for c in range(3)]
                color=sum(B,F(0))/3
                total+=sum(F(s1*s2*m(h,p,(0,1))*m(h,q,(0,1)))*color for h in H)/len(H)/U
                if p is not None and p==q:
                    reduced+=s1*s2*sum(B,F(0))/(18*U)
assert total==reduced and total!=0
print('Exact nonzero arbitrary ordered tensor trace reduction PASS; uf=',2*total)
