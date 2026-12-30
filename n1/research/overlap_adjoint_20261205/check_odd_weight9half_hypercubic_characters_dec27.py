"""Exact character restriction for the proper signed-permutation H subgroup."""
from itertools import permutations, product
from collections import Counter
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
sp=[[1,0,0,0,0,1],[0,1,0,0,-1,0],[0,0,1,1,0,0]]
sm=[[1,0,0,0,0,-1],[0,1,0,0,1,0],[0,0,1,-1,0,0]]
def parity(p):
    return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
def product_int(xs):
    q=1
    for x in xs: q*=x
    return q
def restricted(M,B):
    R=[]
    for a in B:
        row=[]
        for b in B:
            val=sum(a[i]*M[i][j]*b[j] for i in range(6) for j in range(6))
            assert val%2==0
            row.append(val//2)
        R.append(row)
    return R
def characters(A):
    u=sum(A[i][i] for i in range(3))
    tr2=sum(A[i][j]*A[j][i] for i in range(3) for j in range(3))
    assert (u*u+tr2)%2==0
    return u,(u*u+tr2)//2-1
D=Counter()
for p in permutations(range(4)):
    for s in product([-1,1],repeat=4):
        if parity(p)*product_int(s)!=1:continue
        M=[[0]*6 for _ in range(6)]
        for i,(a,b) in enumerate(pairs):
            x,y=p[a],p[b]
            j=pairs.index(tuple(sorted((x,y))))
            M[j][i]=s[a]*s[b]*(1 if x<y else -1)
        u,U=characters(restricted(M,sp));v,V=characters(restricted(M,sm));D[u,v,U,V]+=1
assert sum(D.values())==192
assert sum(k*u*v for (u,v,U,V),k in D.items())==0
assert sum(k*U*v for (u,v,U,V),k in D.items())==0
assert sum(k*u*V for (u,v,U,V),k in D.items())==0
print("PASS 192 signed proper permutations; both finite Hom multiplicities zero",dict(D))
