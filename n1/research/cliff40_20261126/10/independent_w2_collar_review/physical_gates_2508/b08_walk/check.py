from fractions import Fraction as F
N=36; V=N**4; d=12*V
b=4-F(1,12*V); a=F(314,100*72)
assert (b-1)**2+2*b*(a*a/2-a**4/24)>(3+F(1,800))**2
assert 9+4*F(22,7*72)**2<(3+F(13,10000))**2
q=F(2400,2401)
for L,r,ex in [(120000,d,21),(96000,432,17)]:
    assert F(L+1,2401)>ex*F(2303,1000)
    assert F(r,2*(L+1))/(1-q)*F(1,10**ex)<F(1,10**15)
def MM(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def trace(a):return sum(row[i] for i,row in enumerate(a))
def transpose(A):return list(map(list,zip(*A)))
def times(a,z):return [[x*z for x in r] for r in a]
def add(a,b,z=1):return [[x+z*y for x,y in zip(r,s)] for r,s in zip(a,b)]
def inv(A):
    n=len(A); U=[r+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        p=U[j][j]; U[j]=[x/p for x in U[j]]
        for i in range(n):
            if i!=j and (z:=U[i][j]): U[i]=[x-z*y for x,y in zip(U[i],U[j])]
    return [r[n:] for r in U]
n=4
S=[[F(1 if j==i+1 else -1 if i==n-1 and j==0 else 0) for j in range(n)] for i in range(n)]
I=[[F(i==j) for j in range(n)] for i in range(n)]
R=inv(add(times(I,F(4)),S,-1))
B=times(add(R,transpose(R),-1),F(1,2))
assert B!=times(I,0) and transpose(B)==times(B,-1)
assert trace(MM(B,B))<0
# Four-spin Euclidean gamma0 and two spatial Clifford planes represented as
# 2×2 Pauli tensor product (choose real anti commuting factors for all three).
I2=[[1,0],[0,1]]; X=[[0,1],[1,0]]; Z=[[1,0],[0,-1]]
kron=lambda A,B:[[A[i//len(B)][j//len(B)]*B[i%len(B)][j%len(B)] for j in range(len(A)*len(B))] for i in range(len(A)*len(B))]
g0,gi,gj=kron(Z,I2),kron(X,X),kron(X,Z)
P=lambda g,s:times(add(I,g,s),F(1,2))
m,p=P(gi,-1),P(gi,1)
assert trace(MM(m,p))==0 and trace(MM(MM(g0,m),p))==0
assert trace(MM(MM(MM(g0,m),g0),p))==2
assert trace(MM(MM(MM(m,P(gj,-1)),p),P(gj,1)))==-F(1,2)
print("PASS literal spatial backtrack vs plaquette spin traces, strict AP temporal B and improved rate")
