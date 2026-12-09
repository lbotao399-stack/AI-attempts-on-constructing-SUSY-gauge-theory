"""Independent exact finite checks of the R98 Taylor and chiral coefficient algebra.
Neither small tori nor finite convolution tests establish uniform analytic estimates.
All scalar arithmetic uses fractions or Gaussian integer/fraction pairs.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import lcm

# Clifford algebra with four Hermitian gamma's, Euclidean square +1.
# Coefficients a+ib have exact rational components. Trace is 4 times scalar part.
zero=(0,0); one=(1,0); ii=(0,1)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[0],-a[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a): return a[0],-a[1]
def gs(a,b):
    out=dict(a)
    for m,c in b.items(): out[m]=add(out.get(m,zero),c)
    return {m:c for m,c in out.items() if c!=zero}
def sc(a,c): return {m:mul(u,c) for m,u in a.items() if mul(u,c)!=zero}
def pm(a,b):
    out={}
    for m,u in a.items():
        for n,v in b.items():
            parity=sum((n&((1<<j)-1)).bit_count() for j in range(4) if m&(1<<j))%2
            c=mul(u,v); c=neg(c) if parity else c
            out[m^n]=add(out.get(m^n,zero),c)
    return {m:c for m,c in out.items() if c!=zero}
def chain(*xs):
    res={0:one}
    for x in xs: res=pm(res,x)
    return res
def star(a): return {m:neg(conj(c)) if (m.bit_count()*(m.bit_count()-1)//2)%2 else conj(c) for m,c in a.items()}
def trace(a): return mul((4,0),a.get(0,zero))
gamma=[{1<<j:one} for j in range(4)]
Gamma=chain(*gamma); identity={0:one}
assert pm(Gamma,Gamma)==identity and star(Gamma)==Gamma

def phase(n): return (one,ii,(-1,0),(0,-1))[n%4]
# Literal four-AP shifted N=2 free Fourier grid, including lifted seam signs.
# The inverse kernel is decomposed O, M, T (T includes i and sign).
# m=-1/4, W=4, sin p = ±1, p=s*pi/2, all exact.
from functools import lru_cache
@lru_cache(None)
def kernel(a,b,typ,sig,tau):
    acc={}; m=F(-1,4); d=(m+4)**2+4+tau**2
    for p in product((-1,1),repeat=4):
        if typ=='O':
            P=chain(Gamma,{1<<j:(0,pj) for j,pj in enumerate(p)})
        elif typ=='M': P=sc(Gamma,(m+4,0))
        elif typ=='T': P=sc(identity,(0,sig*tau))
        else: raise AssertionError(typ)
        coeff=mul(phase(sum(pi*(ai-bi) for ai,bi,pi in zip(a,b,p))),(F(1,16)/d,0))
        acc=gs(acc,sc(P,coeff))
    return acc

def hop(dim,orientation,typ):
    # Color J is skew, sign `orientation` is included in these blocks.
    # The second-order color trace = common real -2 for a fixed generator.
    if typ=='W': return sc(Gamma,(-F(orientation,2),0))
    if typ=='K': return sc(chain(Gamma,gamma[dim]),(F(1,2),0))
    raise AssertionError(typ)
def ends(e,s):
    z,d=e; w=tuple(x+(j==d) for j,x in enumerate(z)); return (z,w) if s==1 else (w,z)

def coeff(e,f,sig,tau,types,hops,ori=None):
    root=(0,0,0,0); out=zero
    for s,t in (product((-1,1),repeat=2) if ori is None else [ori]):
        a,b=ends(e,s); c,d=ends(f,t)
        A=kernel(root,a,types[0],sig,tau); B=kernel(b,c,types[1],sig,tau); C=kernel(d,root,types[2],sig,tau)
        out=add(out,trace(chain(A,hop(e[1],s,hops[0]),B,hop(f[1],t,hops[1]),C,Gamma)))
    return out

def spin_tests():
    counts=defaultdict(int)
    for a,b in product(gamma,repeat=2):
        assert gs(pm(a,b),pm(b,a))==(sc(identity,(2,0)) if a==b else {})
        counts['Clifford']+=1
    for mask in range(16):
        A={mask:(2,3)}; parity=(-1)**mask.bit_count()
        assert chain(Gamma,A,Gamma)==sc(A,(parity,0))
        if parity<0: assert trace(A)==zero
        counts['Clifford']+=1
    sites=[(0,0,0,0),(1,0,0,0),(0,1,1,0)]
    es=[(sites[0],0),(sites[1],0),(sites[2],2)] # includes seam and repeated-edge pair below.
    for tau in (F(1,3),F(2,7)):
        # Kernel adjoint gives opposite imaginary sign, including the AP lifts.
        for a,b,typ in product(sites,sites,('O','M','T')):
            assert star(kernel(a,b,typ,1,tau))==kernel(b,a,typ,-1,tau)
            counts['adjoint']+=1
        for e,f in product(es,repeat=2):
            plus=minus=zero
            for ts,hs in product(product(('O','M','T'),repeat=3),product(('K','W'),repeat=2)):
                P=coeff(e,f,1,tau,ts,hs); Q=coeff(e,f,-1,tau,ts,hs)
                assert Q==(P if ts.count('T')%2==0 else neg(P))
                if 'M' not in ts and hs==('K','K') and ts.count('T')%2==0:
                    for orient in product((-1,1),repeat=2):
                        assert coeff(e,f,1,tau,ts,hs,orient)==zero
                        counts['odd spin']+=1
                plus=add(plus,P); minus=add(minus,Q); counts['imaginary parity']+=1
            # Opposite imaginary traces are conjugate after symmetrizing edge order.
            sop=[zero,zero]
            for ts,hs in product(product(('O','M','T'),repeat=3),product(('K','W'),repeat=2)):
                for i,sig in enumerate((1,-1)): sop[i]=add(sop[i],coeff(f,e,sig,tau,ts,hs))
            assert add(minus,sop[1])==conj(add(plus,sop[0]))
            counts['symmetric adjoint']+=1
        # Exact Wilson orientation identity, keeping arbitrary neighboring kernels
        # at both ends (including lifted seam); no conjugation of inner lines.
        for e,a,b,pt,qt in product(es,sites,sites,('O','M','T'),('O','M','T')):
            z,w=ends(e,1); Pz=kernel(a,z,pt,1,tau); Pw=kernel(a,w,pt,1,tau)
            Qz=kernel(z,b,qt,1,tau); Qw=kernel(w,b,qt,1,tau)
            lhs=gs(chain(Pz,Gamma,Qw),sc(chain(Pw,Gamma,Qz),(-1,0)))
            rhs=gs(chain(Pz,Gamma,gs(Qw,sc(Qz,(-1,0)))),chain(gs(Pz,sc(Pw,(-1,0))),Gamma,Qz))
            assert lhs==rhs
            counts['orientation']+=1
    return counts

def kernel_sums():
    # Finite exact integer-scaled tests of the four chiral gain endpoint cases.
    # Replace log(2+R) by the exact dyadic upper surrogate bit_length(2+R).
    n=0
    for R in range(1,5):
        sites=[z for z in product(range(-R,R+1),repeat=4) if sum(map(abs,z))<=R]
        L=lcm(*range(1,2*R+2)); base=[L//(1+sum(map(abs,z))) for z in sites]
        inner=[[L//(1+sum(abs(v-w) for v,w in zip(a,b))) for b in sites] for a in sites]
        B=R.bit_length()+1
        for i,j,k,p,C,bound in ((3,3,2,8,2000,B),(1,3,2,6,2000,(R+1)**2),(2,4,2,8,3000,B**2),(2,2,2,6,3000,(R+1)**2)):
            val=sum(u**i*sum(v**j*w**k for v,w in zip(row,base)) for u,row in zip(base,inner))
            assert val<=C*bound*L**p; n+=1
        # Closed 4-free-line bound at origin via a truncated convolution.
        # Exact convolution over Z^4 for k_{3,R}; Cauchy identity.
        conv=defaultdict(int)
        for z,u in zip(sites,base):
            for w,v in zip(sites,base): conv[tuple(a+b for a,b in zip(z,w))]+=u**3*v**3
        assert sum(v*v for v in conv.values())<=100000*B*L**12
        n+=1
    return n

def exponent_tests():
    n=0
    for den in range(7,28):
        for num in range(1,den//4+1):
            g=F(num,den)
            if g>=F(1,4):continue
            eta=(1/(2*g)-2)/2
            assert g*(2+eta)<F(1,2)
            for t in (F(1),F(4,3),F(7,4),F(199,100)):
                f=lambda j: 1-F(j,2)+g*(2*j-3-1/t)
                e=lambda K: 1-F(K+1,2)+g*(K+(K+1)*(1+eta))
                for j in range(3,15):
                    assert f(j+1)-f(j)==-F(1,2)+2*g<0
                    assert f(j)<=f(3)
                    assert e(j+1)-e(j)==-F(1,2)+g*(2+eta)<0
                    if g<F(1,5):assert f(3)<0
                    n+=1
                K=3
                while e(K)>=-2: K+=1
                assert e(K)<-2
    return n

if __name__=='__main__':
    print('Exact finite spin checks:',dict(spin_tests()),flush=True)
    print('Exact finite sums:',kernel_sums(),'; rational exponent cases:',exponent_tests(),': PASS')
