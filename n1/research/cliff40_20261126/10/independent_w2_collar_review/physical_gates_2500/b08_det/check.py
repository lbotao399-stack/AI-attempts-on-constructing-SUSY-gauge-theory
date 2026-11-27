from fractions import Fraction as F
N=36; V=N**4; d=12*V
m=F(1,12*V); b=4-m
assert (b-1)**2+b/N**2>(F(3)+F(1,2000))**2
q=F(6000,6001); L=300000
assert F(L+1,6001)>21*F(2303,1000)
assert F(d,2*(L+1))*(1/(1-q))*F(1,10**21)<F(1,10**15)
assert F(1,3)*(1/(1-q))*F(1,10**21)<F(1,10**17)
def det(M):
    A=[list(v) for v in M]; z=F(1)
    for i in range(len(A)):
        p=A[i][i];z*=p
        for j in range(i+1,len(A)):
            r=A[j][i]/p
            A[j]=[x-r*y for x,y in zip(A[j],A[i])]
    return z
# Forward AP cycle test: S^n=-I and determinant is b^n+1, not b^n-1.
for n in (4,6):
    M=[[F(b if i==j else -1 if j==i+1 else 1 if i==n-1 and j==0 else 0) for j in range(n)] for i in range(n)]
    assert det(M)==b**n+1
# Spatial grading exact small directed nonnormal weighted geometry; odd diagonal paths vanish.
K=[[F(0),F(1,3),F(0),F(1,7)],[F(1,8),F(0),F(1,7),F(0)],[F(0),F(-1,4),F(0),F(1,6)],[F(1,5),F(0),F(1,7),F(0)]]
A=K
for k in range(1,12):
    if k%2: assert sum(A[i][i] for i in range(4))==0
    A=[[sum(x*y for x,y in zip(r,c)) for c in zip(*K)] for r in A]
assert N//2*3==54 and d==46656*432 and 16*(12*N**3)**2>5*10**12
print('PASS temporal AP determinant, true N36 rate and memory, odd-walk cancellation')
