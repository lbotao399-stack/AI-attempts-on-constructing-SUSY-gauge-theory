"""Independent root checks of finite thermal compression, exact rational matrices."""
from fractions import Fraction as F
from itertools import product

def ident(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]
def matmul(a,b):
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))] for i in range(len(a))]
def plus(a,b):
    return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def minus(a,b):
    return [[x-y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(s,a):
    return [[s*x for x in u] for u in a]
def diag(a):
    return [[a[i] if i==j else F(0) for j in range(len(a))] for i in range(len(a))]
def powm(a,n):
    r=ident(len(a))
    for _ in range(n): r=matmul(r,a)
    return r
def tr(a):
    return sum((a[i][i] for i in range(len(a))), F(0))
def dot(a,b):
    return sum((x*y for u,v in zip(a,b) for x,y in zip(u,v)),F(0))
def hs2(a):
    return dot(a,a)
count_scalar=count_matrix=count_iso=0
for x,y,n in product([F(0),F(1,7),F(1,2),F(1),F(5,3),F(3)],[F(0),F(1,7),F(1,2),F(1),F(5,3),F(3)],range(2,20,2)):
    assert (x**(n//2)-y**(n//2))**2 <= y**n+(n-1)*x**n-n*x**(n-1)*y
    count_scalar+=1
# X diagonal with rational square root; P rank 2 with a rational unit normal.
normals=[(F(3,5),F(4,5),F(0)),(F(1,3),F(2,3),F(2,3)),(F(2,7),F(3,7),F(6,7)),(F(0),F(0),F(1))]
for root,normal,n in product([(F(1),F(2),F(3)),(F(2,3),F(4,5),F(7,8)),(F(1),F(1),F(1,2)),(F(1),F(1),F(1))],normals,range(2,14,2)):
    sh=diag(root); X=matmul(sh,sh)
    Q=[[u*v for v in normal] for u in normal]; P=minus(ident(3),Q)
    assert matmul(P,P)==P and matmul(Q,Q)==Q
    Y=matmul(matmul(P,X),P); Zp=matmul(matmul(sh,P),sh)
    Xn=powm(X,n); Yn=powm(Y,n); Zpn=powm(Zp,n)
    epsZ=tr(matmul(Q,Xn)); Z=tr(Xn)
    assert tr(Yn)==tr(Zpn)
    assert 0<=Z-tr(Zpn)<=n*epsZ
    d2=hs2(minus(powm(X,n//2),powm(Zp,n//2)))
    d2raw=hs2(minus(powm(X,n//2),powm(Y,n//2)))
    assert d2<=n*epsZ and d2raw<=2*n*epsZ
    assert tr(matmul(powm(X,n-1),minus(X,Zp)))==epsZ
    count_matrix+=1
    # Rank-one isometry fixture with rational X^(1/2)v norm: v=(3/5,4/5),
    # root=(1,1) or particular rational ellipse pairs.
for a,b,c in [(F(3,5),F(4,5),F(1)),(F(5,13),F(12,13),F(2)),(F(7,25),F(24,25),F(3))]:
    # Choose eigenvalue roots so X^(1/2)v=(c*3/5,c*4/5).
    v=[[a],[b]]; V=[[F(3,5)],[F(4,5)]]
    sh=diag([c*F(3,5)/a,c*F(4,5)/b]); X=matmul(sh,sh)
    P=matmul(v,[[a,b]]); Y=matmul(matmul(P,X),P)
    Zp=matmul(matmul(sh,P),sh)
    assert Y==scale(c*c,P) and Zp==scale(c*c,matmul(V,[[F(3,5),F(4,5)]]))
    for u,w,z in product([F(-1),F(0),F(2)],repeat=3):
        A=[[u,w],[w,z]]
        B=matmul(matmul(sh,A),sh); BY=matmul(matmul(P,B),P)
        AY=matmul(matmul([[F(3,5),F(4,5)]],A),V)[0][0]
        assert BY==scale(c*c*AY,P)
        for n in range(2,12,2):
            # At modular s=0, exact lift preserves the two weighted source trace.
            H=powm(Zp,n//2)
            ctrace=tr(matmul(matmul(matmul(H,A),H),A))
            assert ctrace==c**(2*n)*AY*AY
            count_iso+=1
print("Exact scalar convex tangents:",count_scalar)
print("Exact thermal noncommuting projections:",count_matrix)
print("Exact normalized lifted source and s=0 trace:",count_iso)
