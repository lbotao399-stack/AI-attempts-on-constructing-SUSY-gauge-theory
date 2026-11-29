from fractions import Fraction as F
from itertools import permutations, product
def det(A):
    n=len(A)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
               * mul(A[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def mul(x):
    a=F(1)
    for y in x:a*=y
    return a
def pf(A,ids):
    if not ids:return F(1)
    return sum((-1)**(j+1)*A[ids[0]][ids[j]]*pf(A,ids[1:j]+ids[j+1:]) for j in range(1,len(ids)))
def exact_case(n,c):
    # M^(1/2)=diag(r_i)/sqrt(2), so all congruence entries are rational.
    r=[F(5,8) if j%2 else F(5,6) for j in range(n)]
    P=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            P[i][j]=c*(i+2*j+1);P[j][i]=-P[i][j]
    J=[[r[i]*P[i][j]*r[j]/2 for j in range(n)] for i in range(n)]
    # Pair exponent has coefficient J_ij once for i<j. Its higher even
    # coefficients are Pf minors, not multiples of degrees or signs.
    wave=[pf(J,tuple(j for j in range(n) if mask>>j&1))
          for mask in range(1<<n) if mask.bit_count()%2==0]
    norm=sum(v*v for v in wave)
    if n==2:assert norm==1+J[0][1]**2
    if n==4:
        corner=J[0][1]*J[2][3]-J[0][2]*J[1][3]+J[0][3]*J[1][2]
        assert norm==1+sum(J[i][j]**2 for i in range(n) for j in range(i+1,n))+corner**2
    A=[[F(i==j)+sum(J[k][i]*J[k][j] for k in range(n)) for j in range(n)]for i in range(n)]
    assert norm**2==det(A) and norm>1
    return norm
print('2 mode exterior norm', exact_case(2,F(1,7)))
print('4 mode exterior norm', exact_case(4,F(1,11)))
points=list(product(range(6),repeat=3))
for x in points:
    for i in range(3):
        y=list(x);y[i]=(y[i]+1)%6
        assert sum(x)%2 != sum(y)%2
for x,y in product([F(-3,4),F(-1,3),F(0),F(1,5),F(3,4)],repeat=2):
    assert (1/((1-x)*(1-y))+1/((1+x)*(1+y)))/2>=1
assert 216*6*F(1,4)*2*3==1944 and 1944*F(1,4)**2==F(243,2)
assert F(243,2)/18==F(27,4) and 6*F(27,4)==F(81,2)
assert 16**648 < 10**233*7**648
assert 16**1296 < 10**467*7**1296   # (16/7)^1296 < 10^(2*193+81)
assert 8070+193==8263 and 8263+382==8645
print('exact native parity, Frobenius factor, and decimal floors: Z>10^-8263, p_vac>10^-8645')

