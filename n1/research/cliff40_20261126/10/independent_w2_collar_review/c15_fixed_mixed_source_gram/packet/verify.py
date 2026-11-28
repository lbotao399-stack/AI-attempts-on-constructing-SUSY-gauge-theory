from fractions import Fraction as F
from itertools import product

fibers=[]
for t in (-1,1):
    M=((2,t),(t,2))
    det = M[0][0]*M[1][1]-M[0][1]*M[1][0]
    assert M[0][0]>0 and det==3 and (M[0][0]-1)*M[1][1]-M[0][1]*M[1][0]==1
    # Q=(1,0), v=(0,1); symmetric M represents either tensor component.
    inv = ((F(2,det),F(-t,det)),(F(-t,det),F(2,det)))
    for i,j in product(range(2),repeat=2):
        assert sum(M[i][k]*inv[k][j] for k in range(2))==int(i==j)
    fibers.append((t,inv[0][1]))
mean=lambda f: sum((f(t,b) for t,b in fibers),F(0))/len(fibers)
base=mean(lambda t,b:b)
score=mean(lambda t,b:t*b)-mean(lambda t,b:t)*base
gram=mean(lambda t,b:b*b)
assert (base,score,gram)==(0,F(-1,3),F(1,9))
print(f'positive two-fiber denominator: mixed={base}, score_covariance={score}, gram={gram}')
