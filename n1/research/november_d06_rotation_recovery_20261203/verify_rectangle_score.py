"""Exact finite audits for D06 R94. No sampling, Wilson-law input or continuum certification."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, product

def moved(x, d, step, n):
    y = list(x); y[d] = (y[d]+step) % n
    return tuple(y)

def perimeter(x, i, j, a, b, n):
    start=x; result=[]
    for direction, sign, size in [(i,1,a),(j,1,b),(i,-1,a),(j,-1,b)]:
        for _ in range(size):
            y=moved(x,direction,sign,n)
            result.append(((direction,x if sign==1 else y),sign))
            x=y
    assert start==x
    assert len(set(e for e,_ in result))==len(result)
    return tuple(result)

def shapes(L):
    return [(1,1)] + [(a,b) for ell in range(2,L+1) for a,b in [(ell,1),(1,ell)]]

def geometry(n,L,require=True):
    # Translation invariance reduces it to planes through the origin, without
    # bounding the other endpoints or suppressing periodic wraps in-plane.
    # Rectangles in a parallel translate cannot contain a link at the origin
    # or any of the other tested pairs together, unless in that tested plane.
    origin=(0,)*4
    rectangles={}
    byedge={}
    for i,j in combinations(range(4),2):
        for x1,x2 in product(range(n),repeat=2):
            x=moved(moved(origin,i,x1,n),j,x2,n)
            for a,b in shapes(L):
                tag=(x,i,j,a,b); w=perimeter(x,i,j,a,b,n)
                rectangles[tag]=w
                for edge,_ in w: byedge.setdefault(edge,set()).add(tag)
    def both(e,f):return byedge.get(e,set())&byedge.get(f,set())
    count=0
    for i,j in combinations(range(4),2):
        e=(i,origin); f=(j,origin)
        ep=(i,moved(origin,i,1,n)); fp=(j,moved(origin,j,1,n))
        m,mi,mj=both(e,f),both(ep,f),both(e,fp)
        el=(origin,i,j,1,1); longi={(origin,i,j,a,1) for a in range(2,L+1)}
        longj={(origin,i,j,1,b) for b in range(2,L+1)}
        assert m=={el}|longi|longj and mi==longi and mj==longj and not mi&mj
        count+=1
        for a,b in shapes(L)[1:]:
            if a>1: kpair=(f,(j,moved(origin,i,a,n)))
            else: kpair=(e,(i,moved(origin,j,b,n)))
            found=both(*kpair)
            if require: assert found=={(origin,i,j,a,b)}
            elif max(a,b)*2==n: assert len(found)==2
            count+=1
    # Only two-dimensional planes through origin can contain an origin link.
    for d in range(4):
        hits=byedge[(d,origin)]
        for ell in range(2,L+1):
            assert sum(max(a,b)==ell for _,i,j,a,b in hits)==3*(2*ell+2)
            count+=1
    return count

def q(x):return tuple(map(Q,x))
def qm(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def invq(x):return (x[0],-x[1],-x[2],-x[3])
def neg(x):return tuple(-v for v in x)
def scale(x,c):return tuple(v*c for v in x)
def chain(*xs):
    u=(1,0,0,0)
    for x in xs:u=qm(u,x)
    return u
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
units=[q([int(i==j) for i in range(4)]) for j in (1,2,3)]
ts=[scale(u,Q(1,2)) for u in units]
pool=[scale(q(v),Q(1,5)) for v in [(3,4,0,0),(0,3,0,4),(0,0,-4,3),(-3,0,4,0),(4,-3,0,0)]]
pool += [scale(q((s,1,1,-1)),Q(1,2)) for s in (-1,1)]
assert all(dot(v,v)==1 for v in pool)
def color_case(n,L,seed):
    origin=(n-1,n-1);i,j=0,1
    e=(i,origin); f=(j,origin); ep=(i,moved(origin,i,1,n));fp=(j,moved(origin,j,1,n))
    @lru_cache(None)
    def u(z):
        d,(x,y)=z;return pool[(17*d+7*x+3*y+5*x*y+seed*(d+x+1))%len(pool)]
    def eval_word(w,replace):
        mats=[]
        for edge,sgn in w:
            m=u(edge); t=replace.get(edge)
            if sgn<0:m=invq(m)
            if t is not None:
                m=qm(t,m) if sgn>0 else neg(qm(m,t))
            mats.append(m)
        return chain(*mats)
    def mixed(w,p,t,h,s):
        if any(all(z!=k for z,_ in w) for k in (p,h)): return Q(0)
        return -eval_word(w,{p:t,h:s})[0]
    count=0
    for a,b in shapes(L):
        w=perimeter(origin,i,j,a,b,n)
        c=eval_word(w,{})[0]
        for t,s in product(ts,repeat=2):
            slide1=chain(invq(u(e)),t,u(e))
            slide2=chain(invq(u(f)),s,u(f))
            bare=mixed(w,e,t,f,s)
            iso=bare-mixed(w,ep,slide1,f,s)-mixed(w,e,t,fp,slide2)
            assert iso==(bare if (a,b)==(1,1) else 0)
            if t==s:assert bare==-c/4
            count+=1
        if (a,b)==(1,1):continue
        # For both orientations choose the edge with positive sign as first,
        # cyclically rotate the word so it begins with that edge; the opposite
        # short edge has inverse sign, then the return tail C remains.
        shortaxis=j if a>1 else i
        idx=next(h for h,(z,sgn) in enumerate(w) if z[0]==shortaxis and sgn==1)
        w=w[idx:]+w[:idx]
        idx2=next(h for h,(z,sgn) in enumerate(w) if z[0]==shortaxis and sgn==-1)
        edge=w[0][0];edge2=w[idx2][0]
        tail=eval_word(w[idx2+1:],{})
        assert eval_word(w,{})[0]==c
        frame=[chain(tail,t,invq(tail)) for t in ts]
        assert all(dot(v1,v2)==(Q(1,4) if i1==i2 else 0)
                   for i1,v1 in enumerate(frame) for i2,v2 in enumerate(frame))
        for t,s in zip(ts,frame,strict=True):
            assert mixed(w,edge,t,edge2,s)==-c/4
            count+=1
    return count

def mat(a):return tuple(tuple(map(Q,r)) for r in a)
def transpose(a):return tuple(zip(*a))
def mul(a,b):return mat([[dot(r,c) for c in transpose(b)] for r in a])
def add(a,b):return mat([[x+y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)])
def times(a,t):return mat([[v*t for v in r] for r in a])
def sub(a,b):return add(a,times(b,-1))
def eye(n):return mat([[int(i==j) for j in range(n)] for i in range(n)])
def matpow(a,j):
    x=eye(len(a))
    for _ in range(j):x=mul(x,a)
    return x
def sandwich(b,m):return mul(mul(b,m),transpose(b))
def projection():
    G=mat([[5,1],[1,3]]); inv=times(mat([[3,-1],[-1,5]]),Q(1,14))
    B=mat([[2,3],[-1,4],[3,-2]])
    assert mul(G,inv)==eye(2)
    gamma=Q(8); I=eye(2); U=sub(I,times(G,1/gamma))
    # C_native = independent I plus correlated K; only the exact algebra is tested.
    K=sandwich(B,inv); C=add(eye(3),K); p=times(I,0); power=I
    for j in range(9):
        assert sub(I,mul(G,p))==power==matpow(U,j)
        q=sub(times(p,2),mul(mul(p,G),p))
        assert sub(K,sandwich(B,q))==sandwich(B,mul(mul(power,inv),power))
        # L2 residual marks true algebra, not an approximation by independent noise.
        assert sub(C,sandwich(B,q))==add(eye(3),sandwich(B,mul(mul(power,inv),power)))
        p=add(p,times(power,1/gamma));power=mul(power,U)
    # Periodic finite propagation for true convolution. Formal degrees do not
    # require decay or positivity; retain a visibly nonzero outermost coefficient.
    N=31
    def con(x,y):
        ret={}
        for i,u in x.items():
            for j,v in y.items():
                h=(i+j)%N;ret[h]=ret.get(h,0)+u*v
        return {h:v for h,v in ret.items() if v}
    U={0:Q(1,2),1:Q(1,8),N-1:Q(1,8)}
    B={0:Q(2),1:Q(-1)};Bt={(-i)%N:v for i,v in B.items()}
    power={0:Q(1)}; p={}
    for j in range(1,13):
        for h,v in power.items():p[h]=p.get(h,0)+v
        kernel=con(con(B,p),Bt)
        assert all(min(h,N-h)<=j for h in kernel) and j in kernel and N-j in kernel
        power=con(power,U)
    return 9+12

def powers():
    n=0
    for L in range(1,129):
        # Weighted l^2 over lengths times L^5 for site/row fourth-power sums.
        assert sum(l**4 for l in range(1,L+1))<=L**5
        assert sum((l+1)**4 for l in range(1,L+1))<=16*L**5
        n+=2
    assert Q(1,2)-5*Q(1,32)==Q(11,32)>0
    return n+1

if __name__=='__main__':
    ng=sum(geometry(n,L) for n,L in [(3,1),(5,2),(7,3),(8,3),(9,4),(11,5)])
    bound=geometry(6,3,False) # N=2L: unique short-edge witness is genuinely lost
    nc=sum(color_case(11,4,s) for s in range(8))
    print(f'PASS finite 4D incidence/union groups {ng}; wrapping negative control and unaffected groups {bound}')
    print(f'PASS exact rational SU(2) frozen-tangent mixed-Hessian components {nc}')
    print(f'PASS exact noncommuting covariance and periodic support iterations {projection()}')
    print(f'PASS length sums/exponent assertions {powers()}')
