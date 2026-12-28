"""Central current homology in lengths 10 and 11, order 28.

Requires Python >= 3.10 and NumPy. The source columns are ordered in
blocks. Every retained row has a known suffix. Missing earlier entries
are never set to zero for the rank argument. The two reported integers
are lower bounds for ranks over characteristic zero.
"""
from itertools import combinations
from functools import lru_cache
from math import gcd
from sys import argv
assert __debug__
def tri(n):return n*(n+1)//2
def order(P):
    a,b=P
    return 10000*b//(a+b)
def det(P,Q):return P[0]*Q[1]-P[1]*Q[0]
def configs(x,y,r):
    PS=sorted(((i,j) for i in range(x+1) for j in range(y+1) if gcd(i,j)==1),key=lambda t:(sum(t),order(t)))
    @lru_cache(None)
    def cost(i,r):
        return sum(sorted((sum(p)*j for p in PS[i:i+r] for j in range(1,r+1)))[:r]) if len(PS)>i else 9999999
    def walk(t,x,y,r,v):
        if r==0:
            if x==y==0:yield tuple(sorted(v,key=lambda u:order(u[0])))
            return
        for i in range(t,len(PS)):
            if x+y<cost(i,r):break
            a,b=PS[i]
            for p in range(1,r+1):
                m,n=x-a*tri(p),y-b*tri(p)
                if min(m,n)<0:break
                yield from walk(i+1,m,n,r-p,v+[(PS[i],p)])
    return list(walk(0,x,y,r,[]))
def majorizes(src,dst):
    for R in set(dict(src))|set(dict(dst)):
        t=sum(tri(p)*abs(det(P,R)) for P,p in src)-sum(tri(p)*abs(det(P,R)) for P,p in dst)
        if t<0:return False
    return True
import numpy as np
P=int(argv[1]) if len(argv)>1 else 1009
assert P in (1009,1013) and all(P%i for i in range(2,32))
def invariants(s):
    n=len(s)
    def rec(i,stack,hist):
        if i==n:
            if not stack:yield tuple(hist)
            return
        for l in range(min(len(stack),2*s[i])+1):
            if len(stack)+2*s[i]-2*l>2*sum(s[i+1:]):continue
            yield from rec(i+1,stack[:len(stack)-l]+(i,)*(2*s[i]-l),hist+[(k,i) for k in stack[len(stack)-l:]])
    return list(rec(0,(),[]))
def key(p):return (sum(p),p)
def plus(P,Q):return P[0]+Q[0],P[1]+Q[1]
def times(p,n):return p[0]*n,p[1]*n
@lru_cache(None)
def ray(p):
    t=gcd(*p)
    return p[0]//t,p[1]//t
def pack(v):
    return tuple(times(r,j) for r,s in v for j in range(1,s+1))
@lru_cache(None)
def lkey(p):return (order(p),sum(p))
from itertools import product
from collections import Counter,defaultdict
from math import prod,lcm,comb
from hashlib import sha256
from functools import cache
# An integral, strictly subadditive function on distinct rays.
DEN=lcm(*range(1,29))
def norm(u):return sum(a*a*(DEN//(a+b)) for a,b in u)
def region(src,dst):
    # Mark active by open intervals where any hinge is lost.
    R=sorted(set(dict(src))|set(dict(dst)),key=order)
    def loss(Q):return sum(tri(s)*abs(det(P,Q)) for P,s in src)-sum(tri(s)*abs(det(P,Q)) for P,s in dst)
    Q=[loss(plus(i,j)) for i,j in zip(R,R[1:])]
    assert all(v>=0 for v in Q)
    return tuple(p for i,p in enumerate(R) if (i<len(Q) and Q[i]) or (i and Q[i-1]))
def active(src,dst):return sum(dict(src).get(P,0) for P in region(src,dst))
def allrows(x,y,r):
    S=configs(x,y,r)
    T=configs(x,y,r-1)
    L=[82,81,80,73,66,77,69,71,78,76,68,67,75,74,65,79,70,72,26,47,51,59,57,54,53,52,48,50,45,64,62,28,10,63,61,32,17,35,12,44,25,49,46,40,20,42,23,60,30,11,34,33,14,18,56,55,58,16,37,41,39,22,21,19,38,9,29,36,13,27,0,31,15,3,43,24,2,1,8,6,5,7,4]
    if r==11:L=[1,0]
    assert sorted(L)==list(range(len(S)))
    S=[S[k] for k in L]
    print('shape',x,y,r,len(S),len(T),flush=True)
    return S,T,L

def sign(t):
    return (-1)**sum(t[i]>t[j] for j in range(len(t)) for i in range(j))
def sortperm(t):
    perm=tuple(sorted(range(len(t)),key=lambda k:lkey(t[k])))
    return tuple(t[i] for i in perm),perm,sign(perm)
def inv(x):
    return pow(int(x),-1,P)
@cache
def harmonic(s):
    # Inclusion and projection in the symmetric traceless part.
    E=np.zeros((3**s,2*s+1),dtype=np.int64)
    Q=E.T.copy()
    for j,t in enumerate(product(range(3),repeat=s)):
        v=sum(t)
        E[j,v]=(prod(comb(2,a) for a in t)*inv(comb(2*s,v)))%P
        Q[v,j]=1
    assert np.array_equal(Q@E%P,np.eye(2*s+1,dtype=np.int64))
    return E,Q,E@Q%P
@cache
def tensor_harmonic(spins,side):
    out=np.ones((1,1),dtype=np.int64)
    for s in spins:out=np.kron(out,harmonic(s)[side])%P
    return out
@cache
def splitmat(equal):
    A=np.zeros((9,3),dtype=np.int64)
    for u,v in product(range(3),repeat=2):
        if u==v:continue
        k=u+v-1
        A[3*u+v,k]=(v-u)*comb(2,u)*comb(2,v)*inv(2*comb(2,k)*(1+int(equal)))%P
    return A
@cache
def bracket():
    A=np.zeros((3,9),dtype=np.int64)
    for u,v in product(range(3),repeat=2):
        if u!=v:A[u+v-1,3*u+v]=v-u
    return A
@cache
def lapinv(s,e):
    if s==1:
        assert e>1
        return np.eye(3,dtype=np.int64)*inv(e-1)
    n=3**s
    F=np.zeros((n,n),dtype=np.int64)
    E=F.copy()
    w=[]
    for j,t in enumerate(product(range(3),repeat=s)):
        w.append(sum(t)-s)
        for i,u in enumerate(t):
            if u:F[j-3**(s-1-i),j]=u
            if u<2:E[j+3**(s-1-i),j]=2-u
    C=(F@E+np.diag([k*(k+1) for k in w]))*inv(2)%P
    I=np.eye(n,dtype=np.int64)
    A=np.zeros_like(C)
    for r in range(s+1):
        if tri(r)==e:continue
        U=I*inv(e-tri(r))
        for k in range(s+1):
            if k!=r:U=(U@(C-I*tri(k))%P)*inv(tri(r)-tri(k))%P
        A=(A+U)%P
    assert np.array_equal((e*I-C)@A@(e*I-C)%P,(e*I-C)%P)
    return A
def trans(A,M,i,s,t):
    dims=A.shape
    assert 3**s==M.shape[1] and 3**t==M.shape[0]
    C=A.reshape(prod(dims[:i]),3**s,-1)
    return (M@C%P).reshape(dims[:i]+(3,)*t+dims[i+s:])
def permute(A,perm):
    return A.transpose(perm+(len(perm),))
@cache
def cuts(t):
    g=defaultdict(list)
    for i,p in enumerate(t):g[ray(p)].append(i)
    return g
@cache
def uncolored(t):
    # All non-ray boundary terms. Each element is (word, input-permutation, output-permutation, sign).
    terms=[]
    for i,j in combinations(range(len(t)),2):
        if not det(t[i],t[j]):continue
        prem=(i,j)+tuple(k for k in range(len(t)) if k not in (i,j))
        word=(plus(t[i],t[j]),)+tuple(t[k] for k in prem[2:])
        if max(Counter(word).values())>3:continue
        u,post,a=sortperm(word)
        terms.append((u,prem,post,a*sign(prem)))
    return terms
@cache
def splitterms(u):
    # Ordered tensor homotopy. Harmonic projection on preceding rays, local split on one.
    g=cuts(u)
    preceding=[]
    out=[]
    for R in sorted(g,key=key):
        slots=g[R]
        e=sum(gcd(*u[i]) for i in slots)
        for i in slots:
            n=gcd(*u[i])
            for j in range(1,n//2+1):
                word=u[:i]+(times(R,j),times(R,n-j))+u[i+1:]
                if max(Counter(word).values())>3:continue
                t,post,a=sortperm(word)
                out.append((t,tuple(preceding),slots[0],len(slots),e,i,j*2==n,post,(-1)**i*a))
        if any(u[i]!=times(R,k+1) for k,i in enumerate(slots)):break
        preceding.append((slots[0],len(slots)))
    return out
def filtered(t,target):
    for R in set(map(ray,t))|set(map(ray,target)):
        if sum(abs(det(R,p)) for p in t)<sum(abs(det(R,p)) for p in target):return False
    return True
def merge(A,term):
    u,pre,post,a=term
    return a*permute(trans(permute(A,pre),bracket(),0,2,1),post)
def hom(A,term):
    t,projs,i,s,e,l,equal,post,a=term
    for j,k in projs:
        if k>1:A=trans(A,harmonic(k)[2],j,k,k)
    B=trans(A,lapinv(s,e),i,s,s)
    return a*permute(trans(B,splitmat(equal),l,1,2),post)
def shape(v):return tuple(2*s+1 for R,s in v)
def spins(v):return tuple(s for R,s in v)
@lru_cache(2048)
def local(src,dst):
    m=sum(spins(src))
    target=pack(dst)
    assert len(target)==m-1 and 2<=m<=5
    @cache
    def reach(t):
        ok=[]
        for a in uncolored(t):
            u=a[0]
            if not filtered(u,target):continue
            if u==target:ok.append((a,None))
            else:
                rem=[b for b in splitterms(u) if reach(b[0])]
                if rem:ok.append((a,rem))
        return ok
    t0=pack(src)
    reach(t0)
    @cache
    def collect(t):
        return {split[0] for edge,T in reach(t) if T for split in T}
    waiting={t0}
    todo=set()
    while waiting:
        t=waiting.pop()
        if t in todo:continue
        todo.add(t)
        waiting.update(collect(t))
    A={t0:tensor_harmonic(spins(src),0).reshape((3,)*m+(-1,))}
    out=np.zeros((3**(m-1),prod(shape(src))),dtype=np.int64)
    for t in sorted(todo,key=norm,reverse=True):
        if t not in A:continue
        z=A.pop(t)%P
        if not z.any():continue
        for edge,T in reach(t):
            U=merge(z,edge)
            if T is None:
                out=(out+U.reshape(out.shape))%P
            else:
                for b in T:
                    V=hom(U,b)
                    key1=b[0]
                    assert norm(key1)<norm(t)
                    if key1 in A:A[key1]=(A[key1]-V)%P
                    else:A[key1]=-V
    assert not A
    return tensor_harmonic(spins(dst),1)@(out%P)%P
@cache
def basis(sp):
    # rows indexed by slot exponents, columns by bracket monomials
    labels=invariants(sp)
    d=tuple(2*s+1 for s in sp)
    steps=[prod(d[i+1:]) for i in range(len(sp))]
    B=np.zeros((prod(d),len(labels)),dtype=np.int64)
    lead=[]
    for k,T in enumerate(labels):
        z={0:1}
        for i,j in T:
            w=defaultdict(int)
            for a,m in z.items():
                w[a+steps[j]]+=m
                w[a+steps[i]]-=m
            z=w
        for a,m in z.items():B[a,k]=m
        lead.append(tuple(sum(b==j for a,b in T) for j in range(len(sp))))
    assert len(set(lead))==len(lead)
    return B%P,lead
def matrix(src,dst):
    R=region(src,dst)
    s,d=[tuple((u,p) for u,p in v if u in R) for v in (src,dst)]
    Z=local(s,d)
    def indices(v):
        l=[i for i,(u,p) in enumerate(v) if u in R]
        h=[i for i,(u,p) in enumerate(v) if u not in R]
        a=(-1)**sum(v[i][1]*v[j][1] for i in l for j in h if i>j)
        return tuple(l+h),len(l),a
    i,m,sg=indices(src)
    j,n,tg=indices(dst)
    B,_=basis(spins(src))
    _,lead=basis(spins(dst))
    ex=tuple(src[q] for q in i[m:])
    assert ex==tuple(dst[q] for q in j[n:])
    comp=B.reshape(shape(src)+(-1,)).transpose(i+(len(i),)).reshape(prod(shape(s)),prod(shape(ex)),-1)
    rows=[]
    for t in lead:
        a=0
        for k in j[:n]:a=a*shape(dst)[k]+t[k]
        b=0
        for k in j[n:]:b=b*shape(dst)[k]+t[k]
        rows.append(Z[a]@comp[:,b,:]%P)
    return np.array(rows,dtype=np.int64)*sg*tg%P
def prove(r):
    S,T,L=allrows(14,14,r)
    n=len(S)
    sizes=[len(invariants(spins(v))) for v in S]
    assert (len(S),len(T),sum(sizes))==({10:(83,489,2247),11:(2,83,58)})[r]
    schedule=defaultdict(list)
    for j,w in enumerate(T):
        candidates=[(i,active(v,w)) for i,v in enumerate(S) if majorizes(v,w)]
        cut=max([0]+[i+1 for i,m in candidates if m>5])
        needed=[i for i,m in candidates if i>=cut]
        if needed:schedule[cut].append((j,needed))
    pivot={}
    checksum=sha256()
    blocks=rows_read=0
    for a in range(n):
        for j,needed in schedule[a]:
            mats={i:matrix(S[i],T[j]) for i in needed}
            for i,D in mats.items():
                checksum.update(f'{a},{j},{i}:'.encode())
                checksum.update(D.astype('<i8').tobytes())
            blocks+=len(mats)
            rows=len(invariants(spins(T[j])))
            rows_read+=rows
            for row in range(rows):
                X={i:t[row].copy() for i,t in mats.items() if t[row].any()}
                while X:
                    k=max(X)
                    assert k>=a
                    i=int(np.flatnonzero(X[k])[-1])
                    t=int(X[k][i])
                    if (k,i) not in pivot:
                        pivot[k,i]={u:v*inv(t)%P for u,v in X.items()}
                        break
                    for u,v in pivot[k,i].items():
                        if u<a:continue
                        y=(X.get(u,0)-t*v)%P
                        if y.any():X[u]=y
                        else:X.pop(u,None)
    print('prime',P,'length',r,'blocks',blocks,'rows',rows_read,'entries',checksum.hexdigest(),flush=True)
    print('length',r,'domain',sum(sizes),'lower',len(pivot),'kernel upper',sum(sizes)-len(pivot),flush=True)
    assert len(pivot)=={10:1971,11:58}[r]
    return len(pivot)

if __name__=='__main__':
    inc=prove(11)
    out=prove(10)
    print('central upper',2247-out-inc)
