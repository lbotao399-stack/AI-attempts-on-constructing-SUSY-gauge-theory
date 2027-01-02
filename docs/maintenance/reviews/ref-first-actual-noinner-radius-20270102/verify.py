from itertools import permutations, product
import random
rng=random.Random(432)
def add(x,i,s,n):
    y=list(x);y[i]=(y[i]+s)%n;return tuple(y)
def signed(x,c,h,n):
    p,s=h;z=list(c)
    for i in range(4):z[p[i]]=(c[p[i]]+s[i]*(x[i]-c[i]))%n
    return tuple(z)
def parent(x,N,L,M,cut):
    mid=tuple(((a+2*N-1)//2)%N for a in x)
    src=tuple((a-b-1)%N for a,b in zip(mid,cut))
    return tuple(((a+(L-1)//2)//L)%M for a in src)
def dist(x,y,M):return max(min((a-b)%M,(b-a)%M) for a,b in zip(x,y))
def route(z,order):return [(i,1 if z[i]>=0 else -1) for i in order for _ in range(abs(z[i]))]
def walk(x,path,n):
    for i,s in path:
        y=add(x,i,s,n)
        yield (x if s==1 else y),i,x,y
        x=y
count=0
hs=list(product(permutations(range(4)),product([1,-1],repeat=4)))
for N,L,J in ((21,3,2),(35,5,1),(33,3,1)):
    M=N//L;n=2*N;P=(J+3)*L-1
    for h in hs:
        cut=tuple(rng.randrange(N) for _ in range(4));pivot=tuple((2*(a+1)+1)%n for a in cut)
        b=tuple(rng.randrange(M) for _ in range(4))
        x=tuple((2*(a+1+L*v)+1)%n for a,v in zip(cut,b))
        root=parent(signed(x,pivot,h,n),N,L,M,cut)
        assert root==signed(b,(0,)*4,h,M)
        # Full possible pair/prelim connector path, both hard halves.
        v=tuple(rng.randint(-P,P) for _ in range(4));w=tuple(rng.randint(-P,P) for _ in range(4))
        i=rng.randrange(4);o=tuple(rng.sample(range(4),4))
        path=[(i,1)]*L+route(v,o)+route(tuple(b-a for a,b in zip(v,w)),o)+route(tuple(-a for a in w),o)+[(i,1)]*L
        assert len(path)<=16*P+2*L
        hard=[s for s in path for _ in range(2)]
        for j,(base,axis,a,b1) in enumerate(walk(x,hard,n)):
            other=add(base,axis,1,n)
            store=signed(base if h[1][axis]==1 else other,pivot,h,n)
            assert dist(root,parent(store,N,L,M,cut),M)<=j+1
            count+=1
        # True retained ell with complete four-edge face and negative stored endpoint.
        R=9; xx=tuple(rng.randrange(n) for _ in range(4));rp=parent(signed(xx,pivot,h,n),N,L,M,cut)
        path=[(rng.randrange(4),rng.choice([-1,1])) for _ in range(R)]
        i,j=rng.sample(range(4),2);path +=[(i,1),(j,1),(i,-1),(j,-1)]
        for zz,(base,axis,a,b1) in enumerate(walk(xx,path,n)):
            if zz<R:continue
            other=add(base,axis,1,n)
            st=signed(base if h[1][axis]==1 else other,pivot,h,n)
            assert dist(rp,parent(st,N,L,M,cut),M)<=R+4
            count+=1
print(f'PASS {count} exact physical stored read/parent checks')
