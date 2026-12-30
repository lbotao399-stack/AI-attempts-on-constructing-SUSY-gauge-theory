import itertools as I, sympy as s
from sympy import Matrix, zeros, eye
i=s.I
P=[Matrix([[0,1],[1,0]]),Matrix([[0,-i],[i,0]]),Matrix([[1,0],[0,-1]])]
G=[s.BlockMatrix([[zeros(2),-i*p],[i*p,zeros(2)]]).as_explicit() for p in P]+[s.BlockMatrix([[zeros(2),eye(2)],[eye(2),zeros(2)]]).as_explicit()]
assert all(G[a]*G[b]+G[b]*G[a]==2*int(a==b)*eye(4) for a in range(4) for b in range(4))
planes=list(I.combinations(range(4),2)); F1=list(I.product(range(4),planes))
def F(a,b,c):
 if b==c:return zeros(1,24)
 r=zeros(1,24)
 r[0,F1.index((a,tuple(sorted((b,c)))))]=1 if b<c else -1
 return r
B=Matrix.vstack(*[F(a,b,c)+F(b,c,a)+F(c,a,b) for a,b,c in I.combinations(range(4),3)])
M=Matrix.vstack(*[sum((F(a,a,b) for a in range(4)),zeros(1,24)) for b in range(4)])
X1=Matrix.hstack(*G)
pairs=list(I.combinations_with_replacement(range(4),2))
X2=s.BlockMatrix([[sum((G[a] for a in range(4) if tuple(sorted((a,b)))==pair),zeros(4)) for pair in pairs] for b in range(4)]).as_explicit()
assert (B.rank(),Matrix.vstack(B,M).rank(),X1.rank(),X2.rank())==(4,8,4,16)
assert G[0]*G[1]*G[2]*G[3]==s.diag(1,1,-1,-1)
assert 6*16+12*11//2+4*24+6*4*5//2==318
print('PASS exact ranks Bianchi, Maxwell, Dirac, D2: 4 8 4 16, weight-five 318')
