from fractions import Fraction as F
from itertools import product
def t(A):return list(zip(*A))
def m(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in t(B)] for a in A]
def diag(xs):return [[x if j==i else 0 for j in range(len(xs))] for i,x in enumerate(xs)]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def sq(A):return tr(m(t(A),A))
def powm(A,j):
    R=diag([1]*len(A))
    for _ in range(j):R=m(R,A)
    return R
n=4
count=0
for shift,u,v in product(range(1,4),range(3),range(3)):
    # Gauge-invariant loop representations abstracted as a truncated
    # positive kinetic charge model; A and T are noncommuting.
    H=[[F(int(i==j)*3+i+j+shift,1+i+j) for j in range(n)] for i in range(n)]
    A=[[(i==j)+m(t(H),H)[i][j] for j in range(n)] for i in range(n)]  # A^1/2 label
    kh=diag([F(1,j+1) for j in range(n)])
    T=m(m(A,m(kh,kh)),A)
    M=[[F((i+2)*(j+3),1+i+j) if (i+j)%2 else 0 for j in range(n)] for i in range(n)]
    R=[F(4),F(2),F(-1),F(-5)]
    Tmarked=m(m(A,m(m(kh,diag(R)),kh)),A)
    bundles=[]
    for d in (0,1):
        B=m(m(powm(T,u+d),M),powm(T,v))
        L=m(m(kh,A),B); norm=sq(L); assert norm>0
        p=[sum(x*x for x in row)/norm for row in L]
        assert sum(p)==1
        mean=sum(x*y for x,y in zip(p,R))
        var=sum(x*(y-mean)**2 for x,y in zip(p,R))
        assert tr(m(m(t(B),T),B))==norm
        assert tr(m(m(t(B),Tmarked),B))/norm==mean
        mu=F(-3,7)
        assert sq(m(diag([x+mu for x in R]),L))/norm==var+(mu+mean)**2
        z=F(7,9); channel=[z**(j*(j+2)) for j in range(n)]
        assert sq(m(diag([z**(j*(j+2)) for j in range(n)]),L))/norm==sum(pj*y*y for pj,y in zip(p,channel))
        bundles.append((norm,L,mean,var))
        count+=5
    a,b=bundles; weight=a[0]/(a[0]+b[0])
    mu=-weight*a[2]-(1-weight)*b[2]
    actual=sum(sq(m(diag([x+mu for x in R]),q[1])) for q in bundles)/(a[0]+b[0])
    assert actual==weight*a[3]+(1-weight)*b[3]+weight*(1-weight)*(a[2]-b[2])**2
    count+=1
print(f'{count} exact noncommuting midpoint, Casimir projection and paired same-real-shift checks')
