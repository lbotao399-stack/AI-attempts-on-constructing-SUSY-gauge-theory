"""A deterministic Hodge computation in the color and dotted singlets.

Python >= 3.10, no third party imports. A letter (e,d,a,u) denotes an odd c (e=0)
or an even b (e=1), with d ordinary derivatives including the initial derivative
of c, a second-direction indices, color coordinate u in the dual of Sym^2.
"""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from math import comb,factorial,prod
from sys import argv
P=1000003
assert __debug__ and all(P%i for i in range(2,1001))

def parts(n,k,lo):
    if k==0:
        if n==0:yield ()
        return
    for i in range(lo,n//k+1):
        for t in parts(n-i,k-1,i):
            yield (i,)+t

def sectors(N,r,h):
    # h is the number of even letters
    for a in range(r,N-2*h+1):
        for c in parts(a,r,1):
            for b in parts(N-2*h-a,h,0):
                yield tuple((e,d,k) for e,D in enumerate((c,b))
                            for d,k in sorted(Counter(D).items()))

def carts(T):
    return sum(2*u-2 for e,d,a,u in T),sum(d-2*a for e,d,a,u in T)

@lru_cache(None)
def segment(e,d,k):
    out=defaultdict(list)
    choices=combinations_with_replacement if e else combinations
    for T in choices([(e,d,a,u) for a in range(d+1) for u in range(3)],k):
        out[carts(T)].append(T)
    return dict(out)

def states(C,n,m):
    if not C:
        if not n and not m:yield ()
        return
    d=segment(*C[0])
    if len(C)==1:
        yield from d.get((n,m),())
        return
    for (i,j),rows in d.items():
        for R in states(C[1:],n-i,m-j):
            for L in rows:yield L+R

def sizes(C):
    count={(0,0):1}
    for G in C:
        z=defaultdict(int)
        for (i,j),L in segment(*G).items():
            for (a,b),v in count.items():
                z[a+i,b+j]+=len(L)*v
        count=z
    return count[0,0],count[0,0]-count[2,0]-count[0,2]+count[2,2]

def inc(A,i,t):
    v=(A.get(i,0)+t)%P
    if v:A[i]=v
    else:A.pop(i,None)
def axpy(A,B,t):
    for i,v in B.items():inc(A,i,v*t)
def scale(A,t):return {x:y*t%P for x,y in A.items()}

def sort(T):
    C=[x for x in T if not x[0]]
    if len(set(C))<len(C):return 0,()
    s=(-1)**sum(x>y for i,x in enumerate(C) for y in C[i+1:])
    return s,tuple(sorted(T))

def raises(T):
    a={}
    for i,(e,d,b,u) in enumerate(T):
        for z,v in (((e,d,b,u+1),-u-1 if u<2 else 0),((e,d,b-1,u),b)):
            if v:
                s,W=sort(T[:i]+(z,)+T[i+1:])
                if s:inc(a,W,s*v)
    return a

def null(C):
    raw,dim=sizes(C)
    if not dim:return raw,[]
    piv={}
    out=[]
    count=0
    for T in states(C,0,0):
        count+=1
        a=raises(T)
        b={T:1}
        while a:
            j=max(a)
            if j not in piv:
                s=pow(a[j],-1,P)
                piv[j]=scale(a,s),scale(b,s)
                break
            x,y=piv[j]
            s=-a[j]
            axpy(a,x,s)
            axpy(b,y,s)
        else:
            assert b
            out.append(b)
    assert count==raw and len(out)==dim and len(piv)==raw-dim
    return raw,out

@lru_cache(None)
def deriv(e,d,b,u):
    out=defaultdict(int)
    for i in range(d-b+1):
        for j in range(b+1):
            if not i+j:continue
            if not e and i+j==d:continue
            w=comb(d-b,i)*comb(b,j)
            for v in range(3):
                t=u+1-v
                if 0<=t<=2 and v!=t:
                    x=(0,i+j,j,v)
                    y=(e,d-i-j,b-j,t)
                    if e or x<y:out[x,y]+=w*(t-v)
    return tuple(out.items())

def differential(T):
    out=defaultdict(int)
    sign=1
    for i,x in enumerate(T):
        for Z,w in deriv(*x):
            s,R=sort(T[:i]+Z+T[i+1:])
            if s:out[R]+=s*sign*w
        if not x[0]:sign=-sign
    return {R:w for R,w in out.items() if w}

def adjoint(T):
    out=defaultdict(int)
    for i,(f,d,b,u) in enumerate(T):
        if f:break
        for j in range(i+1,len(T)):
            e,D,B,U=T[j]
            v=u+U-1
            if not 0<=v<=2 or u==U:continue
            a=(e,d+D,b+B,v)
            s,R=sort((a,)+T[:i]+T[i+1:j]+T[j+1:])
            if not s:continue
            sign=(-1)**(i+(0 if e else j-1))
            w=comb(d+D,d)*(U-u)*comb(2,u)*comb(2,U)
            assert w%comb(2,v)==0
            out[R]+=s*sign*(w//comb(2,v))
    return {R:w for R,w in out.items() if w}

def metric(T):
    A=prod(comb(2,u) for e,d,b,u in T)*prod(factorial(k) for k in Counter(T).values())
    B=prod(comb(d,b) for e,d,b,u in T)
    return A,B

def check_single_letters(n):
    # Integer checks on generators imply the identities on their products.
    tests=0
    for e in range(2):
        for d in range(1-e,n+1-2*e):
            for b,u in product(range(d+1),range(3)):
                Z=((e,d,b,u),)
                D=differential(Z)
                d2=defaultdict(int)
                comm=defaultdict(int)
                for T,a in D.items():
                    for R,t in differential(T).items():d2[R]+=a*t
                    for R,t in raises(T).items():comm[R]+=a*t
                for T,a in raises(Z).items():
                    for R,t in differential(T).items():comm[R]-=a*t
                assert not any(d2.values()) and not any(y%P for y in comm.values())
                tests+=1
    return tests

def check_multi(T):
    # Test both directions against the Fock norm of each monomial.
    A,B=metric(T)
    for R,s in adjoint(T).items():
        a,b=metric(R)
        assert differential(R)[T]*A*b==s*a*B
    for R,s in differential(T).items():
        a,b=metric(R)
        assert adjoint(R)[T]*A*b==s*a*B

def image(v,op):
    a={}
    for T,s in v.items():axpy(a,op(T),s)
    return a

def rank(L):
    piv={}
    for a in L:
        a=dict(a)
        while a:
            i=max(a)
            if i not in piv:
                piv[i]=scale(a,pow(a[i],-1,P))
                break
            axpy(a,piv[i],-a[i])
    return len(piv)

def test(N,r,h):
    inp=[]
    out=[]
    both=[]
    stats=[0,0,0,0,0]
    for C in sectors(N,r,h):
        count,L=null(C)
        stats[0]+=1
        stats[1]+=count
        stats[2]=max(stats[2],count)
        if not L:continue
        stats[3]+=1
        check_multi(next(iter(L[0])))
        stats[4]+=1
        for v in L:
            u=image(v,adjoint)
            w=image(v,differential)
            assert not image(v,raises)
            assert not image(u,raises) and not image(w,raises)
            assert not image(w,differential) and not image(u,adjoint)
            inp.append(u)
            out.append(w)
            both.append(u|w)
    ranks=len(out),rank(inp),rank(out),rank(both)
    print('N r b',N,r,h,'partitions cartan max singlet_blocks adjoint_tests',
        *stats,'dim rank(D*) rank(D) rank(pair)',*ranks,flush=True)
    assert ranks[1]+ranks[2]==ranks[3]<=ranks[0]
    return ranks

def main():
    N,r=map(int,argv[1:3]) if len(argv)>1 else (14,8)
    assert 0<r<=N<=24 and N%2==0
    print('single-letter checks',check_single_letters(N))
    rows=[test(N,r,h) for h in range((N-r)//2+1)]
    if (N,r)==(14,8):
        assert rows==[(46,36,10,46),(15,14,1,15),(0,0,0,0),(0,0,0,0)]
        assert test(18,12,0)==(0,0,0,0)
        print('Hodge injectivity PASS')
if __name__=='__main__':main()
