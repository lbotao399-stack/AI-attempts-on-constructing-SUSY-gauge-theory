from fractions import Fraction as F
from random import Random
from itertools import combinations, product
rng=Random(9301)
# Exact finite periodic periodization check: two stable 1d convolution
# components and rational orthogonal rotation into a true matrix block.
O=[[F(3,5),F(-4,5)],[F(4,5),F(3,5)]]
def diag_rot(a,b):
    return [[O[i][0]*a*O[j][0]+O[i][1]*b*O[j][1] for j in range(2)] for i in range(2)]
def mm(a,b):return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def ma(*aa):return [[sum(x[i][j] for x in aa) for j in range(2)] for i in range(2)]
def period(lam,C,r,N):
    r%=N
    return C*(lam**r+lam**(N-r))/(1-lam**N)
steps=0
for N in range(3,31):
    G=[diag_rot(period(F(1,2),F(1,3),r,N),period(F(1,3),F(1,8),r,N)) for r in range(N)]
    for r in range(N):
        v=ma(mm(diag_rot(5,10),G[r]),mm(diag_rot(-2,-3),G[(r-1)%N]),mm(diag_rot(-2,-3),G[(r+1)%N]))
        assert v==[[F(r==0 and i==j) for j in range(2)] for i in range(2)]
        steps+=1
# Literal native Laurent algorithm, sparse integral coefficient ring.
# Each key is (flattened independent exponent, tuple exterior masks).
def accum(out,key,val):
    if val:
        out[key]=out.get(key,0)+val
        if not out[key]:del out[key]
def sub(A,B):
    out=dict(A)
    for key,v in B.items():accum(out,key,-v)
    return out
def delta(T,slot,group=None,act=()):
    out={}
    for (e,S),v in T.items():
        for j in range(4):
            if not (S[slot]>>j)&1:continue
            s=list(S);s[slot]^=1<<j;s=tuple(s)
            sign=(-1)**((S[slot]&((1<<j)-1)).bit_count())
            en=list(e)
            if group is None:
                for g in act:en[4*g+j]-=1
            else:en[4*group+j]+=1
            accum(out,(tuple(en),s),sign*v)
            accum(out,(e,s),-sign*v)
    return out
def lift(T,g,slot):
    out={}
    for (e,S),v in T.items():
        for j in range(4):
            if S[slot]>>j:continue # all source axes strictly below j
            a=e[4*g+j]
            if not a:continue
            es=list(e);s=list(S);s[slot]|=1<<j;s=tuple(s)
            for k in range(j+1,4):es[4*g+k]=0
            sign=(-1)**S[slot].bit_count() * (1 if a>0 else -1)
            for z in range(0,a) if a>0 else range(a,0):
                es[4*g+j]=z
                accum(out,(tuple(es),s),sign*v)
    return out
def swap(T,act,p):
    out={}
    for (e,S),v in T.items():
        en=list(e)
        for g in act:
            for j in range(4):
                en[4*g+j]=-e[4*g+j] if g==p else e[4*g+j]-e[4*p+j]
        accum(out,(tuple(en),S),v)
    return out
def deplo(T,act,p,last):
    return swap(lift(swap(T,act,p),p,last),act,p)
def evalg(T,g):
    out={}
    for (e,S),v in T.items():
        en=list(e);en[4*g:4*g+4]=[0]*4
        accum(out,(tuple(en),S),v)
    return out
def allcontract(T,k):
    for i in range(k):T=delta(T,i,i)
    return delta(T,k,None,tuple(range(k)))
def coupled(T,k):
    A=tuple(range(k));R=A[:-1];p=k-1
    a=deplo(T,A,p,k);b=delta(a,p,p);c=deplo(b,A,p,k)
    c0=evalg(c,p);e=deplo(c0,R,p-1,k)
    f=lift(sub(c,delta(e,k,None,A)),p,p)
    v=sub(a,delta(f,k,None,A))
    for i in range(k):v=lift(v,i,i)
    return v
masks=[(1<<i)|(1<<j) for i,j in combinations(range(4),2)]
liftcount=0
for k in (2,3):
    for it in range(12):
        U={}
        for _ in range(2):
            e=tuple(rng.randrange(-2,3) for j in range(4*k))
            s=tuple(rng.choice(masks) for _ in range(k+1))
            accum(U,(e,s),rng.choice([-2,-1,1,2]))
        T=allcontract(U,k)
        for i in range(k):assert not delta(T,i,i)
        assert not delta(T,k,None,tuple(range(k)))
        V=coupled(T,k)
        assert allcontract(V,k)==T
        liftcount+=1
# Exact rank-four invariant decoder under a proper rational rotation.
rot=[[F(3,5),-F(4,5),F(0)],[F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(A,v):return [dot(row,v) for row in A]
for _ in range(100):
    co=[rng.randrange(-9,10) for k in range(3)]
    def tensor(v):
        return co[0]*dot(v[0],v[1])*dot(v[2],v[3])+co[1]*dot(v[0],v[2])*dot(v[1],v[3])+co[2]*dot(v[0],v[3])*dot(v[1],v[2])
    basis=[[F(i==j)for j in range(3)]for i in range(3)]
    assert [tensor([basis[i] for i in c]) for c in ((0,0,1,1),(0,1,0,1),(0,1,1,0))]==co
    assert tensor([basis[0]]*4)==sum(co)
    vv=[[F(rng.randrange(-4,5),5)for j in range(3)]for i in range(4)]
    assert tensor(vv)==tensor([mv(rot,v)for v in vv])
print(f"PASS {steps} exact inverse-periodization block entries, {liftcount} exact literal n=3/4 coupled Laurent lift round-trips and 100 color decoder cases")
