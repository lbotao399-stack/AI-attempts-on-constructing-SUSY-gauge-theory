"""Exact noncommuting two-link fixture for the sphere-generator product identity."""
from fractions import Fraction as Q

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,v): return [dot(row,v) for row in A]
def trans(A): return list(zip(*A))
def mm(A,B): return [[dot(row,col) for col in trans(B)] for row in A]
def trace(A): return sum(r[i] for i,r in enumerate(A))
def quad(v,A,w): return dot(v,mv(A,w))

lam=(4,9); sq=(2,3)
qs=([Q(-4,5),Q(3,5),Q(0),Q(0)], [Q(1,2),Q(1,2),Q(-1,2),Q(1,2)])
force=([Q(2,7),Q(-3,5),Q(1,4),Q(-1,2)],[Q(1,3),Q(-4,9),Q(2,3),Q(5,8)])
# Mixed-sign and south-branch, no norm approximation.
assert all(dot(q,q)==1 for q in qs)
m=[Q(i-2,11) for i in range(6)]
eta=[sq[e]*qs[e][k+1] for e in range(2) for k in range(3)]
x=[v-w for v,w in zip(eta,m)]
L=[lam[i//3] for i in range(6)]
B=[[Q(1+(i+j+2)*(i*j-4),7) for j in range(6)] for i in range(6)]
D=[[Q((2-i-j)*(7+i*j),11) for j in range(6)] for i in range(6)]
U=[[B[i][j]/(L[i]+L[j]) for j in range(6)] for i in range(6)]
lamU=[[L[i]*U[i][j] for j in range(6)] for i in range(6)]
assert mm(lamU,D)!=mm(D,lamU)
assert 2*trace(mm(lamU,D))==trace(mm(B,D))
Gamma=[[((L[i] if i==j else 0)-eta[i]*eta[j]) if i//3==j//3 else Q(0)
        for j in range(6)] for i in range(6)]
# Actual generator on the ambient S³ height/tangent restrictions.
Lx=[]; rho=[]
for i in range(6):
    e,k=divmod(i,3); q=qs[e]; f=force[e]; c=q[0]
    g=[(sq[e] if j==k+1 else 0)-eta[i]*q[j] for j in range(4)]
    dl=[(lam[e] if j==0 else 0)+f[j] for j in range(4)]
    Lx.append(3*eta[i]-dot(g,dl))
    rho.append((c-1+Q(3,lam[e]))*eta[i]-dot(g,f)/lam[e]+m[i])
assert Lx==[l*(z+r) for l,z,r in zip(L,x,rho)]
direct=2*dot(Lx,mv(U,x))-2*trace(mm(U,Gamma))
rhs=quad(x,B,x)-trace(B)+2*quad(rho,lamU,x)
rhs+=2*sum(eta[i]*U[i][j]*eta[j] for i in range(6) for j in range(6) if i//3==j//3)
assert direct==rhs
print('PASS exact two heterogeneous S3 links, south-branch, noncommuting HS tests, positive-generator product and trace normalizations.')
