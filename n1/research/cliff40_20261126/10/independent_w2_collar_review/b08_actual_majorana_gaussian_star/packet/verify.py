from fractions import Fraction as F
from itertools import combinations
I2=((1,0),(0,1)); sx=((0,1),(1,0)); sz=((1,0),(0,-1)); ep=((0,1),(-1,0))
def kron(a,b):
    return tuple(tuple(a[i//2][j//2]*b[i%2][j%2] for j in range(4)) for i in range(4))
def tr(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def scale(s,A):return tuple(tuple(s*a for a in row) for row in A)
C=kron(sx,ep); g0=kron(sz,I2); I=kron(I2,I2)
J=scale(-1,mm(C,g0))
assert tr(J)==J and mm(J,J)==I and mm(mm(J,C),tr(J))==scale(-1,C)
def pf(A,idx):
    if not idx:return 1
    return sum((-1)**(j+1)*A[idx[0]][idx[j]]*pf(A,idx[1:j]+idx[j+1:]) for j in range(1,len(idx)))
count=0
for a in (F(1,4),F(1),F(5,7)):
    G=scale(-1/a,C)
    for seam in (-1,1):
        H=mm(mm(scale(seam,J),G),tr(scale(seam,J)))
        assert H==scale(-1,G)
        for k in (0,2,4):
            for picks in combinations(range(4),k):
                assert pf(H,picks[::-1])==pf(G,picks)
                count+=1
    assert pf(G,(0,3))!=pf(G,(3,0))
print(f'{count} normalized Gaussian checks, literal J anti-order exact; identity reflection fails nonzero contact')
