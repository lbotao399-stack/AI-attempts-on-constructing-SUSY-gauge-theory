from fractions import Fraction as F
from itertools import product
def mul(v,w):
    a,b,c,d=v;e,f,g,h=w
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(v):return v[:1]+tuple(-x for x in v[1:])
def leaves(a,b,c,x,y,z):
    return (mul(c,inv(b)),mul(b,inv(a)),mul(inv(x),y),mul(inv(y),z))
def quat(rows):return tuple(map(F,rows))
a,b,c,x,y,z=map(quat,[(0,1,0,0),(0,0,1,0),(0,0,0,1),(F(3,5),0,0,F(4,5)),(F(4,5),F(3,5),0,0),(0,0,-1,0)])
leaf=leaves(a,b,c,x,y,z)
assert leaves(c,b,a,z,y,x)==tuple(inv(leaf[j]) for j in (1,0,3,2))
MM=lambda a,b:[[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
s=lambda k,M:[[k*v for v in r] for r in M]
conj=lambda M:[[v.conjugate() for v in row] for row in M]
trans=lambda M:list(map(list,zip(*M)))
I=lambda n:[[int(i==j) for j in range(n)] for i in range(n)]
def diag(A,B):return [r+[0]*len(B) for r in A]+[[0]*len(A)+r for r in B]
def odd(A,B):return [[0]*len(B)+r for r in A]+[r+[0]*len(A) for r in B]
C=[[0,0,0,1],[0,0,-1,0],[0,1,0,0],[-1,0,0,0]]
g0=diag(I(2),s(-1,I(2)))
gs=[odd(s(1j,x),s(-1j,x)) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
J=s(-1,MM(C,g0))
assert MM(J,J)==I(4)
for g in gs:
    M=MM(g0,g)
    assert trans(conj(M))==s(-1,M)
    assert MM(conj(M),J)==s(-1,MM(J,M))
for a,b,c in product((-2,0,1),repeat=3):
    x=s(a,MM(g0,gs[0])); y=s(b,MM(g0,gs[1])); z=s(c,MM(g0,gs[2]))
    M=[[u+v+w for u,v,w in zip(xx,yy,zz)] for xx,yy,zz in zip(x,y,z)]
    assert MM(trans(conj(M)),M)==s(a*a+b*b+c*c,I(4))
Vs=36**3;rho=F(1,2015539200)
assert 49/rho==98761420800
B=F(2816); Q=sum(B**(-k) for k in (11,13,23,25))
eps=F(75,10**9)/8
assert 8*396**2*Vs*Q*49/rho<eps**2
print('PASS exact electric reflective leaf/CAR algebra, Pauli cap, native b2816 far budget')
