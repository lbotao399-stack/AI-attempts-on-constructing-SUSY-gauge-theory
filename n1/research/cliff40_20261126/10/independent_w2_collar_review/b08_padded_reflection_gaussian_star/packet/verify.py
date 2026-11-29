from itertools import combinations, product

cnt=0
for N,a,t in product(range(3,23),range(-24,25),range(72)):
    q,u=divmod(a-t,N)
    q2,v=divmod(a-u,N)
    assert v==t%N and q2==q+t//N and (a-(t+N))//N==q-1
    if 0<=t<N: assert q==q2
    cnt+=1

# Exact skew test with T diag(1,-1,1,-1) and arbitrary cross-block entries.
G=((0,2,0,3),(-2,0,5,0),(0,-5,0,7),(-3,0,-7,0))
T=(1,-1,1,-1)
def pf(M,idx):
    if not idx: return 1
    return sum((-1)**(j+1)*M[idx[0]][idx[j]]*pf(M,idx[1:j]+idx[j+1:]) for j in range(1,len(idx)))
for n in (0,2,4):
    for idx in combinations(range(4),n):
        prod=1
        for i in idx:prod*=T[i]
        assert prod*pf(G,idx[::-1])==pf(G,idx)
assert pf(G,(0,1))!=pf(G,(1,0))
assert all(T[i]*G[i][j]*T[j]==-G[i][j] for i,j in product(range(4),repeat=2))
print(f'{cnt} exact AP lift checks; degree-2/4 anti-order Gaussian intertwiner and identity negative control')
