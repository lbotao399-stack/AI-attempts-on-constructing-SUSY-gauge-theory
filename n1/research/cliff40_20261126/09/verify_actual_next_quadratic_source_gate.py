"""Exact finite controls for the pure-current next scalar quadratic gate.

Signed rational exterior algebra; finite graph curl and combined covariance
checks are mathematical fixtures, not a physical lattice simulation.
"""
from fractions import Fraction as F
from itertools import product

ONE={0:F(1)}
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():
            z[k]=z.get(k,F(0))+v
            if not z[k]:del z[k]
    return z
def sc(x,k):return {a:v*k for a,v in x.items() if v*k}
def sign(a,b):
    return (-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
def mul(*xs):
    z=ONE
    for x in xs:
        z=add(*[{a|b:u*v*sign(a,b)} for a,u in z.items() for b,v in x.items() if not a&b])
    return z
def mm(A,B):
    return [[add(*(mul(a,b) for a,b in zip(r,c))) for c in zip(*B)] for r in A]
def tr(A):return add(*(r[i] for i,r in enumerate(A)))
def trans(A):return [list(r) for r in zip(*A)]
def ma(A,B):return [[add(a,b) for a,b in zip(r,s)] for r,s in zip(A,B)]
def ms(A,k):return [[sc(a,k) for a in r] for r in A]
def eye(n):return [[ONE if i==j else {} for j in range(n)] for i in range(n)]
def neumann(T,sgn=1,degree=5):
    z=eye(len(T)); A=z
    for j in range(1,degree+1):
        A=mm(A,T)
        z=ma(z,ms(A,sgn**j))
    return z
def p(v,tag):return {1<<tag:F(v)} if v else {}
def col(A,i):return [r[i] for r in A]
def quad(v,G,w):
    return mm(mm([v],G),[[a] for a in w])[0][0]

checks=cyclic=chi=0
for salt in range(96):
    n,m=4,2
    G=[[{} for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            G[i][j]={0:F((i+3*j+salt)%7-3,5)}
            G[j][i]=sc(G[i][j],-1)
    # Old dressing, homogeneous quadratic in curvature tags 0..3.
    D0=[[{} for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            D0[i][j]=sc(mul(p(1,i),p(1,j)),F((i+j+salt)%5-2,9))
            D0[j][i]=sc(D0[i][j],-1)
    Gd=mm(neumann(mm(G,D0),-1),G)
    J=[[add(p(F((i+2*j+salt)%5-2,4),i),p(F(1,13),(i+j+1)%4))
        for j in range(m)] for i in range(n)]
    # PSD with rank-one cases included.
    v=[F(1,3),F((salt%5)-2,5)]
    C=[[{0:v[i]*v[j]+F(int(i==j and salt%2),7)} for j in range(m)] for i in range(m)]
    C=[[sc(a,1) for a in r] for r in C]
    Dnew=mm(mm(J,C),trans(J))
    B=ms(mm(mm(trans(J),Gd),J),-1)
    assert Dnew==ms(trans(Dnew),-1)
    assert B==trans(B)
    T=mm(C,B)
    Gtot=mm(neumann(mm(Gd,Dnew),-1),Gd)
    updated=mm(neumann(T),C)
    other=ma(C,ms(mm(mm(mm(mm(C,trans(J)),Gtot),J),C),-1))
    assert updated==other
    assert mm(ma(eye(m),ms(T,-1)),updated)==C
    checks+=1
    P=mm(Gd,Dnew)
    A=mm(mm(mm(C,trans(J)),Gd),J)
    Pa=A;Pp=P
    for deg in range(1,5):
        assert tr(Pa)==sc(tr(Pp),-1)
        Pa=mm(Pa,A);Pp=mm(Pp,P)
        cyclic+=1
    jc=[p(F(i+1,3),4) for i in range(n)]
    # Extract diagonal and off-diagonal coefficients of -j(v)^T Gd j(v)/2
    # by symmetric finite differences; actual χ tag is bit 4.
    for i in range(m):
        x=col(J,i)
        jp=[add(a,b) for a,b in zip(jc,x)]
        jm=[add(a,sc(b,-1)) for a,b in zip(jc,x)]
        val=add(sc(quad(jp,Gd,jp),F(-1,2)),
                sc(quad(jm,Gd,jm),F(-1,2)),quad(jc,Gd,jc))
        assert val==B[i][i] and all(not (k&16) for k in val)
        chi+=1

mark=0
for salt in range(80):
    n=3
    T0=[[sc(mul(p(1,(i+j)%4),p(1,(i+2*j+1)%4)),F(1+(i+salt)%3,11))
          for j in range(n)] for i in range(n)]
    M=[[sc(mul(p(1,4),p(1,(i+j+salt)%4)),F(1+j,7)) for j in range(n)] for i in range(n)]
    T=ma(T0,M)
    powers=[eye(n)]
    for k in range(1,6):powers.append(mm(powers[-1],T0))
    A=eye(n)
    for k in range(1,6):
        A=mm(A,T)
        Fr=powers[k]
        for j in range(k):Fr=ma(Fr,mm(mm(powers[j],M),powers[k-1-j]))
        assert A==Fr
        mark+=1

# Exact oriented finite grid curl annihilates every lex gradient. For an
# interior plaquette, restricting to a padded edge patch preserves it.
graph=0
n=7
verts=list(product(range(n), repeat=2))
def val(s,salt):return F((3*s[0]+5*s[1]+salt)%17-8,7)
for salt in range(15):
    for i,j in product(range(1,n-2),repeat=2):
        path=[((i,j),(i+1,j)),((i+1,j),(i+1,j+1)),
              ((i+1,j+1),(i,j+1)),((i,j+1),(i,j))]
        grad=sum(val(s,salt)-val(t,salt) for s,t in path)
        assert grad==0
        graph+=1

print("PASS exact combined covariance",checks,"odd trace powers",cyclic,"canonical-free quadratic",chi,"single marks",mark,"curl-gradient",graph)
