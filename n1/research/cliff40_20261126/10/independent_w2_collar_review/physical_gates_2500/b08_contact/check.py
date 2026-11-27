from fractions import Fraction as F
from itertools import product
def pf(A):
    if not A:return F(1)
    return sum((-1)**(j+1)*A[0][j]*pf([[A[i][k] for k in range(len(A)) if k not in (0,j)] for i in range(len(A)) if i not in (0,j)]) for j in range(1,len(A)))
def B(u,v):
    return [[x*y-z*t for y,t in zip(v,u)] for x,z in zip(u,v)]
def add(A,S,z=1):
    return [[x+z*y for x,y in zip(a,b)] for a,b in zip(A,S)]
def A(m):
    M=[[F(0)]*6 for _ in range(6)]
    for j,a in enumerate((m+2,m+3,m+5)):
        i=2*j; M[i][i+1]=a; M[i+1][i]=-a
    return M
U=(1,0,2,0,0,0); V=(0,1,0,0,0,0); W=(3,0,0,0,4,0)
S1=B(U,V); S2=B(W,V)
for m,x,y in product((F(-2),F(0),F(3)),(F(-1),F(2)),(F(1),F(-3))):
    base=A(m); f=pf(base)
    d1=pf(add(base,S1))-f; d2=pf(add(base,S2))-f
    assert pf(add(add(base,S1,x),S2,y))==f+x*d1+y*d2
    assert d1==(m+3)*(m+5) and d2==3*d1
    assert f==(m+2)*(m+3)*(m+5)
assert pf(A(F(-2)))==0 and pf(add(A(F(-2)),S1))==3
# Pf bordering identity for a fixed invertible m=0 and two actual source columns.
k=F(17)
border=[a+[u,v] for a,u,v in zip(A(0),U,V)]+[[-u for u in U]+[0,k],[-v for v in V]+[-k,0]]
# U^T A^-1 V=-1/2 in original skew convention.
assert pf(border)==pf(A(0))*(k-F(1,2))
b=12*36**3
assert b==559872 and 5*10**12<16*b*b<5.1*10**12
print("PASS source-star degrees, contact shared probe, Pf-zero raw continuation, bordering and physical sizes")
