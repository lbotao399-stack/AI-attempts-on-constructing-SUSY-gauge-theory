"""Exact check of two-order AP reindexing with arbitrary covariant time hops."""
from random import Random
rng = Random(4018)
def tr(A): return list(map(list, zip(*A)))
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def edit(A,B,sign=1): return [[x+sign*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def dot(a,b): return sum(x*y for x,y in zip(a,b))

for i in range(1200):
    n=rng.randrange(3,8)
    T=[[0]*n for _ in range(n)]
    for j in range(n):
        T[j][(j+1)%n]=(1 if j+1<n else -1)*rng.choice([-1,1])
    Tstar=tr(T)
    R=[[rng.randrange(-4,5) for j in range(n)] for i in range(n)]
    com1=edit(mm(Tstar,R),mm(R,Tstar),-1)
    com2=edit(mm(T,R),mm(R,T),-1)
    a=[rng.randrange(-7,8) for j in range(n)]
    def b(q):
        t,q=divmod(q,n)
        return [((-1 if t%2 else 1)*a[q] if j==q else 0) for j in range(n)]
    def D(q):
        return [x-y for x,y in zip(mv(T,b(q+1)),mv(Tstar,b(q-1)))]
    k=rng.randrange(-3*n,3*n)
    lhs=sum(dot(D(q+k),mv(R,b(q)))+dot(b(q+k),mv(R,D(q))) for q in range(n))
    rhs=sum(dot(b(q+k),mv(com1,b(q-1)))-dot(b(q+k),mv(com2,b(q+1))) for q in range(n))
    assert lhs==rhs, (n,k,lhs,rhs)
print("1200 exact arbitrary-kernel AP two-order reindexing checks.")
