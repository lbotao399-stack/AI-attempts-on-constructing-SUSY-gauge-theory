from fractions import Fraction as F
from itertools import product

def norm(d):
    z=sum(d.values())
    return {x:v/z for x,v in d.items()}
count=0
for n,k,b in product((2,3,4,5,6), (F(1,2),F(2,3),F(3,5)), (F(1,2),F(1,3))):
    terms=[(i,(i+1)%n) for i in range(n)]
    def solve(S):
        if len(S)==1: return {(0,):F(1,2),(1,):F(1,2)}
        mid=len(S)//2
        A,B=S[:mid],S[mid:]
        cut=[(S.index(i),S.index(j)) for i,j in terms if i in S and j in S and ((i in A)!=(j in A))]
        return norm({x+y:px*py*k**sum((x+y)[i]!=(x+y)[j] for i,j in cut)
                     for x,px in solve(A).items() for y,py in solve(B).items()})
    ans=solve(tuple(range(n)))
    E=lambda x: sum(x[i]!=x[j] for i,j in terms)
    W=lambda x: b if sum(x)%2 else F(1)
    assert ans==norm({x:k**E(x) for x in product((0,1),repeat=n)})
    assert norm({x:p*W(x)*b**E(x) for x,p in ans.items()})==norm({x:W(x)*(k*b)**E(x) for x in ans})
    count+=2
print(count,'exact periodic bisection and weighted rejection checks passed')
