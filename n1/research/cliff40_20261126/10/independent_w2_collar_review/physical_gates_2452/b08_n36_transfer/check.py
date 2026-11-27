from fractions import Fraction as F
from itertools import combinations
N=36; V=N**4; Vs=N**3
eta=F(1,12*V); rho=F(1,1200*V); e=eta+rho
gap=F(8,N*N)
assert 1-e/gap>F(99,100)**2
assert F(536,1000)*F(101,1200)<F(24,100)**2
assert 2*F(101,1200)/F(3,4)**2<F(55,100)**2
assert (F(4)+eta)**2+4<F(20001,1000)
assert F(20001,1000)**3<10**4
L=4*(N*N//6)*12**2
assert L==124416
assert F(4)*L*(2+1/rho)<10**16
assert 4*(2+(1/rho)**64)<10**642
# Real exact skew block control: Pf and signed complementary minors in coordinates.
p=[F(2),F(-3),F(5)]
def pf(A):
    if not A:return F(1)
    return sum((-1)**(j+1)*A[0][j]*pf([[A[i][k] for k in range(len(A)) if k not in (0,j)] for i in range(len(A)) if i not in (0,j)]) for j in range(1,len(A)))
size=6
A=[[F(0) for _ in range(size)] for i in range(size)]; Ai=[[F(0) for _ in range(size)] for i in range(size)]
for k,s in enumerate(p):
    i=2*k; j=i+1; A[i][j]=s; A[j][i]=-s; Ai[i][j]=-1/s; Ai[j][i]=1/s
for k in (1,2,3):
    for I in combinations(range(size),2*k):
        J=sorted(set(range(size))-set(I))
        l=pf(A)*pf([[Ai[i][j] for j in I] for i in I])
        rr=(-1)**sum(I)*pf([[A[i][j] for j in J] for i in J])
        assert l==rr
# Exact signed-to-absolute identity with cancellation allowed.
Zp,Zm=F(4),F(1,7); Np,Nm=F(9,5),F(-2,11)
fa=(Np+Nm)/(Zp+Zm); fs=(Np-Nm)/(Zp-Zm)
assert fs-fa==(-2*Nm+2*Zm*fa)/(Zp-Zm)
print("PASS expanded low-W cutoff, literal volume constants, complete Wick cofactors, signed ratio")
