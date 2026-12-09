"""R97 finite exact checks, not volume-uniform heat/Sobolev or Gibbs estimates.
All matrices and Laurent coefficients use integer or rational arithmetic.
The Fourier check is on genuine all-AP four-tori at m=-1/4, with spin
coefficients separated in the scalar and four Clifford channels.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm
from random import Random

def plus(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(k,a): return [[k*x for x in r] for r in a]
def minus(a,b): return plus(a,scale(-1,b))
def mm(a,b): return [[sum(i*j for i,j in zip(r,c)) for c in zip(*b)] for r in a]
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def chain(*m):
    ans=m[0]
    for z in m[1:]: ans=mm(ans,z)
    return ans
def inv(a):
    n=len(a); E=eye(n); w=[list(r)+s for r,s in zip(a,E)]
    for i in range(n):
        j=next(j for j in range(i,n) if w[j][i]); w[j],w[i]=w[i],w[j]
        w[i]=[v/w[i][i] for v in w[i]]
        for j in range(n):
            if j!=i: w[j]=[x-w[j][i]*y for x,y in zip(w[j],w[i])]
    return [r[n:] for r in w]
def lift(a): # Realification on real⊕imaginary inputs
    n=len(a); return [r+[Q(0)]*n for r in a]+[[Q(0)]*n+r for r in a]
def junit(n): return [[Q((j==i-n)-(j==i+n)) for j in range(2*n)] for i in range(2*n)]
def mats():
    rng=Random(30397); nd=nb=0
    for n in (2,3,4):
        I=eye(n)
        for case in range(4):
            def sym():
                m=[[Q(rng.randrange(-3,4),4) for _ in I] for _ in I]
                return plus(m,list(zip(*m)))
            h=sym(); h0=sym(); d=minus(h,h0)
            A=minus(I,scale(Q(1,256),mm(h,h))); B=minus(I,scale(Q(1,256),mm(h0,h0)))
            Ap=[I]; Bp=[I]
            for j in range(1,8):
                Ap.append(mm(Ap[-1],A)); Bp.append(mm(Bp[-1],B))
                rhs=mm(Ap[j],d)
                for i in range(j):
                    k=j-1-i
                    e=plus(chain(Ap[i],h,d,Bp[k],h0),chain(Ap[i],d,Bp[k],h0,h0))
                    rhs=minus(rhs,scale(Q(1,256),e))
                assert minus(mm(Ap[j],h),mm(Bp[j],h0))==rhs
                nd+=1
            for tau in (Q(1,8),Q(2,5)):
                G=inv(minus(lift(h0),scale(tau,junit(n))))
                Z=inv(minus(lift(h),scale(tau,junit(n))))
                a=scale(-1,mm(G,lift(d))); power=eye(2*n); series=scale(0,G)
                for _ in range(5): series=plus(series,mm(power,G)); power=mm(power,a)
                assert plus(series,mm(power,Z))==Z
                # Re (H-i*tau)^-1 represented without complex floats.
                reg=mm(h,inv(plus(mm(h,h),scale(tau*tau,I))))
                assert [r[:n] for r in Z[:n]]==reg
                nb+=1
    return nd,nb

z0=(0,0,0,0)
def psum(a,b,k=1):
    c=defaultdict(int,a)
    for z,n in b.items(): c[z]+=k*n
    return {z:n for z,n in c.items() if n}
def conv(a,b):
    c=defaultdict(int)
    for z,n in a.items():
        for w,m in b.items(): c[tuple(i+j for i,j in zip(z,w))]+=n*m
    return {z:n for z,n in c.items() if n}
def alias(a,N):
    # z=u+N*t, phase=(-1)^sum(t) for the all-AP Fourier grid.
    c=defaultdict(int)
    for z,n in a.items():
        u=tuple(x%N for x in z); t=sum(x//N for x in z)
        c[u]+=(-1 if t%2 else 1)*n
    return {z:n for z,n in c.items() if n}

# Exact Q[zeta_8], zeta_8^4=-1.
def cadd(a,b): return tuple(x+y for x,y in zip(a,b))
def cneg(a): return tuple(-x for x in a)
def basis(k,n=1):
    k%=8; return tuple(n*(1 if k<4 else -1) if i==k%4 else 0 for i in range(4))
def cmul(a,b):
    ans=[0]*4
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            ans[(i+j)%4]+=u*v*(-1 if i+j>=4 else 1)
    return tuple(ans)
def cstar(a):
    t=(0,0,0,0)
    for i,u in enumerate(a): t=cadd(t,basis(-i,u))
    return t
def eval8(a,k):
    bins=[0]*8
    for z,c in a.items(): bins[sum(u*v for u,v in zip(z,k))%8]+=c
    return tuple(bins[i]-bins[i+4] for i in range(4))

def fourier():
    # 4H0=gamma5 (A+sum_i gamma_i B_i), B_i anti-Hermitian;
    # 16H0^2=A²-sum_i B_i². Test all five independent coefficients.
    A={z0:15}; B=[]
    for i in range(4):
        e=tuple(int(i==j) for j in range(4)); ne=tuple(-x for x in e)
        A[e]=A[ne]=-2; B.append({e:2,ne:-2})
    q=conv(A,A)
    for b in B: q=psum(q,conv(b,b),-1)
    d=psum({z0:1600},q,-1) # 40² times (I-(4H0)^2/40²)
    chars=list(product((1,3,5,7),repeat=4))
    # Signed folding is exact for each heat convolution; ℓ1 contracts.
    checka=checkf=checkp=0
    for c in [A]+B:
        ker=c.copy(); fold4=alias(c,4); fold3=alias(c,3)
        fx=[eval8(c,k) for k in chars]; dx=[eval8(d,k) for k in chars]
        for j in range(4):
            assert fold4==alias(ker,4) and fold3==alias(ker,3)
            assert max(sum(abs(v) for v in f.values()) for f in (fold4,fold3))<=sum(abs(v) for v in ker.values())
            checka+=3
            for k,expected in zip(chars,fx):
                assert eval8(fold4,k)==expected
                checkf+=1
            # Exact 4D Plancherel on the shifted N=4 grid. Include
            # two spatial moment weights; these are finite identities only.
            for order in (0,1,2):
                wk={z:v*(sum(x*x for x in z)**order) for z,v in fold4.items()}
                energy=(0,0,0,0)
                for k in chars:
                    val=eval8(wk,k); energy=cadd(energy,cmul(val,cstar(val)))
                assert energy==(256*sum(v*v for v in wk.values()),0,0,0)
                checkp+=1
            if j<3:
                ker=conv(ker,d)
                fold4=alias(conv(fold4,alias(d,4)),4); fold3=alias(conv(fold3,alias(d,3)),3)
                fx=[cmul(x,y) for x,y in zip(fx,dx)]
    return checka,checkf,checkp

def riesz():
    # Literal local ℓ¹-ball sums with abs kernels, integer-scaled using a
    # common denominator. Test endpoint convolution k3*k2 <= C*k1 and
    # ensuing double/cubic/quartic sums for THESE radii, not beyond.
    cn=0
    for R in range(1,6):
        sites=[z for z in product(range(-R,R+1),repeat=4) if sum(map(abs,z))<=R]
        d=[1+sum(map(abs,z)) for z in sites]
        L=lcm(*range(1,2*R+2)); A=[(L//u)**2 for u in d]
        K=[[(L//(1+sum(abs(a-b) for a,b in zip(z,w))))**3 for w in sites] for z in sites]
        b=[sum(x*y for x,y in zip(row,A)) for row in K]  # k3 * k2 times L^5
        assert all(bi*di<=40*L**5 for bi,di in zip(b,d))
        quad=sum(ai*bi for ai,bi in zip(A,b)); cub=sum(bi*bi*di for bi,di in zip(b,d))
        bd=[bi*di for bi,di in zip(b,d)]
        quart=sum(u*sum(v*k for v,k in zip(bd,row)) for u,row in zip(bd,K))
        assert quad<=1000*(1+R)*L**7 and cub<=10000*(1+R)**3*L**10
        assert quart<=100000*(1+R)**5*L**13
        cn+=len(sites)+3
    return cn

def powers():
    count=0
    for d in range(16,150):
        for n in range(1,d//8 +1):
            g=Q(n,d)
            if g>=Q(1,8): continue
            assert max(-Q(1,2)+3*g,-1+5*g,-Q(3,2)+Q(41,4)*g)<-Q(1,8)+g<0
            assert -Q(1,2)+Q(9,4)*g<0
            count+=1
        for n in range(1,d//5+1):
            k=Q(n,d)
            if k>=Q(1,5): continue
            assert max(k-Q(1,4),k/2-Q(1,8))<k/2-Q(1,10)<0
            count+=1
    return count

if __name__=='__main__':
    d,b=mats(); a,f,p=fourier(); r=riesz(); s=powers()
    print(f'{d} exact noncommuting Duhamel identities; {b} rational imaginary-resolvent/Born cases; '
          f'{a} signed-fold/L1 checks; {f} exact cyclotomic AP Fourier evaluations; '
          f'{p} shifted-grid Parseval/moment identities; {r} finite 4D Riesz bounds; '
          f'{s} rational exponent cases: PASS')
