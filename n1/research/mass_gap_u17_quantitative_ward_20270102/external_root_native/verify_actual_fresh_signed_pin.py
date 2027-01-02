"""Exact Gaussian-rational check of the actual Paper physical signed Spin/Pin lift."""
from fractions import Fraction as Q
from itertools import permutations, product
Z=(Q(0),Q(0)); O=(Q(1),Q(0)); I=(Q(0),Q(1))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def M(rows): return tuple(tuple((Q(x),Q(0)) if isinstance(x,int) else x for x in row) for row in rows)
def madd(A,B): return tuple(tuple(add(a,b) for a,b in zip(x,y)) for x,y in zip(A,B))
def scale(c,A): return tuple(tuple(mul(c,a) for a in x) for x in A)
def tuple_sum(xs):
    s=Z
    for x in xs: s=add(s,x)
    return s
def mm(A,B):
    return tuple(tuple(tuple_sum(mul(A[i][k],B[k][j]) for k in range(4)) for j in range(4)) for i in range(4))
def adj(A): return tuple(tuple(conj(A[j][i]) for j in range(4)) for i in range(4))
def cm(A): return tuple(tuple(conj(x) for x in r) for r in A)
# Literal Paper.Step02 and Paper.Symmetry matrices.
G=[M([[0,0,0,neg(I)],[0,0,neg(I),0],[0,I,0,0],[I,0,0,0]]),
   M([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   M([[0,0,neg(I),0],[0,0,0,I],[I,0,0,0],[0,neg(I),0,0]]),
   M([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
F=M([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]])
J=M([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
Id=M([[int(i==j) for j in range(4)] for i in range(4)])
def flip(i): return mm(F,G[i])
def swap(i,j):
    return Id if i==j else scale((Q(1,2),Q(1,2)),mm(F,madd(G[i],scale((Q(-1),Q(0)),G[j]))))
def permspin(p):
    q=list(p); U=Id; n=0
    for i in range(4):
        j=q[i]; U=mm(U,swap(j,i)); n+=int(i!=j)
        q=[i if v==j else j if v==i else v for v in q]
    assert q==list(range(4))
    return U,n
cnt=0
for perm in permutations(range(4)):
    P,n=permspin(perm)
    for eps in product((1,-1),repeat=4):
        U=P; m=n
        for i,e in enumerate(eps):
            if e==-1: U=mm(U,flip(i)); m+=1
        assert mm(adj(U),U)==Id and mm(U,adj(U))==Id
        for i in range(4):
            assert mm(mm(U,G[i]),adj(U))==scale((Q(eps[i]),Q(0)),G[perm[i]])
        assert mm(mm(U,F),adj(U))==scale((Q((-1)**m),Q(0)),F)
        A=mm(J,cm(U)); B=mm(U,J)
        assert any(A==scale(v,B) for v in [O,neg(O),I,neg(I)])
        assert all(a*a+b*b<=1 for row in U for a,b in row)
        cnt+=1
print(f'Exact Gaussian-rational diagnostic: {cnt} signed permutation channels PASS unitary, 4 Clifford axes, chirality parity, antiunitary phase, entry bounds.')
