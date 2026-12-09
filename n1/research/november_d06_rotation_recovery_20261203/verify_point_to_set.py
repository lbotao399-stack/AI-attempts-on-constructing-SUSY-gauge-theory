"""Exact finite controls. No fit, random float, or assumption of Wilson mixing."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from random import Random
from collections import Counter

def rank(M):
    M=[list(map(Q,row)) for row in M]; r=0
    for j in range(len(M[0])):
        pivot=next((i for i in range(r,len(M)) if M[i][j]),None)
        if pivot is None: continue
        M[r],M[pivot]=M[pivot],M[r]; a=M[r][j]
        for i in range(r+1,len(M)):
            x=M[i][j]/a
            M[i]=[b-x*c for b,c in zip(M[i],M[r])]
        r+=1
    return r

def minus(A,B): return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def gram(A): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*A)] for a in zip(*A)]
def cutrank():
    rng=Random(88)
    for n in range(3,11):
        for k in range(1,n):
            A=[[rng.randrange(-4,5) if abs(i-j) in (0,1,n-1) else 0 for j in range(n)] for i in range(n)]
            B=[[x if (i<k)==(j<k) else 0 for j,x in enumerate(a)] for i,a in enumerate(A)]
            s=rank(minus(A,B)); assert s<=4 and rank(minus(gram(A),gram(B)))<=2*s
def layer():
    # Two rational symmetric matrices in the same eigenbasis (a nontrivial
    # Hadamard rotation). Changing one eigenvalue changes CDF by at most 1.
    H=[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
    def conj(z): return [[sum(Q(z[k]*u[k]*v[k],4) for k in range(4)) for v in H] for u in H]
    for u in product(range(1,4),repeat=4):
        for v in [u[:2]+(j,)+u[3:] for j in range(1,5)]:
            r=rank(minus(conj(u),conj(v))); a=[0,Q(1,3),Q(1,2),2,8]
            d=[sum(x>=k for x in u)-sum(x>=k for x in v) for k in range(1,5)]
            L=sum(a[x] for x in u)-sum(a[x] for x in v)
            assert max(map(abs,d))<=r and L==sum((a[k]-a[k-1])*d[k-1] for k in range(1,5))
            assert abs(L)<=r*(a[-1]-a[0])

def marginal(p,inds):
    out=Counter()
    for s,w in p.items(): out[tuple(s[i] for i in inds)]+=w
    return out
def expectation(p,f): return sum(w*f(s) for s,w in p.items())
def proj(p,f,inds):
    d=marginal(p,inds); n=Counter()
    for s,w in p.items(): n[tuple(s[i] for i in inds)]+=w*f(s)
    return lambda s: n[tuple(s[i] for i in inds)]/d[tuple(s[i] for i in inds)]
def exp_kl(p,ratio,N):
    res=Q(1)
    for s,w in p.items():
        n=w*N; assert n.denominator==1
        res*=ratio(s)**int(n)
    return res
def norm(p,f): return expectation(p,lambda s:f(s)**2)
def center(p,f):
    a=expectation(p,f); return lambda s:f(s)-a
def entropy_and_projection():
    # States (deep x, boundary b, exterior y). Markov reference has x⊥y | b.
    E=list(product(range(2),repeat=3))
    for t in range(1,5):
        raw={s:t+1+3*s[0]+s[1]+2*s[2]+t*s[0]*s[2] for s in E}
        p={s:Q(v,sum(raw.values())) for s,v in raw.items()}
        def ref(x,b,y):
            px=Q(1+b,4); py=Q(1+b,3); pb=Q(2,5)
            return (pb if b else 1-pb)*(px if x else 1-px)*(py if y else 1-py)
        q={s:ref(*s) for s in E}
        bx=marginal(p,(0,1)); by=marginal(p,(1,2)); b=marginal(p,(1,))
        y=marginal(p,(2,)); qb=marginal(q,(1,)); qbx=marginal(q,(0,1)); qby=marginal(q,(1,2))
        N=lcm(*(w.denominator for w in p.values()))
        cmi=lambda s:p[s]*b[s[1],]/(bx[s[:2]]*by[s[1:]])
        rb=lambda s:b[s[1],]/qb[s[1],]
        rx=lambda s:(bx[s[:2]]/b[s[1],])/(qbx[s[:2]]/qb[s[1],])
        ry=lambda s:(by[s[1:]]/b[s[1],])/(qby[s[1:]]/qb[s[1],])
        ky=lambda s:by[s[1:]]/(b[s[1],]*y[s[2],])
        joint=lambda s:p[s]/(bx[s[:2]]*y[s[2],])
        for s in E:
            assert p[s]/q[s]==cmi(s)*rb(s)*rx(s)*ry(s)
            assert joint(s)==cmi(s)*ky(s)
        C,R,X,Y=(exp_kl(p,rr,N) for rr in (cmi,rb,rx,ry))
        assert min(C,R,X,Y)>=1 and C*R*X*Y==exp_kl(p,lambda s:p[s]/q[s],N)
        assert C*exp_kl(p,ky,N)==exp_kl(p,joint,N)
        f=center(p,lambda s:2*s[0]-4*s[1]+s[2])
        g=proj(p,f,(2,)); h=proj(p,f,(1,2))
        assert norm(p,h)==norm(p,g)+norm(p,lambda s:h(s)-g(s))
        # Two-cube conditional independence under the reference law (not p).
        fx=center(q,lambda s:s[0]); fy=center(q,lambda s:2*s[2])
        hx=proj(q,fx,(1,)); hy=proj(q,fy,(1,))
        cov=expectation(q,lambda s:fx(s)*fy(s))
        assert cov==expectation(q,lambda s:hx(s)*hy(s))
        assert cov**2<=norm(q,hx)*norm(q,hy)
def bessel_mass():
    # f depends on exterior and interior; use two rational mass laws with
    # inequivalent means. The far variables lie in the exterior sigma algebra.
    E=list(product((0,1),repeat=3)); masses=[Q(1,3),Q(2,3)]
    MIX=Counter(); ts=Q(0); op=Q(0)
    for j,mass in enumerate(masses):
        # independent coordinates with different, mass-indexed biased laws
        r=Q(1+j,4)
        p={s:r**sum(s)*(1-r)**(3-sum(s)) for s in E}
        f=center(p,lambda s:(j+1)*s[0]+3*s[1]+s[0]*s[2])
        h=proj(p,f,(1,2)); G=[center(p,lambda s,k=k:s[k]) for k in (1,2)]
        cc=[expectation(p,lambda s:g(s)*f(s)) for g in G]
        assert cc==[expectation(p,lambda s:g(s)*h(s)) for g in G]
        M=r*(1-r)
        assert sum(c*c for c in cc)<=M*norm(p,h)
        ts+=mass*norm(p,h); op+=mass*M
        for i,c in enumerate(cc): MIX[i]+=mass*c
    assert sum(c*c for c in MIX.values())<=ts*op
def geometry():
    for b in range(2,9):
        N=2*b+3
        E=set(product(range(b),repeat=4))
        def shift(x,i,sgn): return x[:i]+((x[i]+sgn)%N,)+x[i+1:]
        bonds=sum(shift(x,i,sgn) not in E for x in E for i in range(4) for sgn in (-1,1))
        assert bonds==8*b**3
        # All inside links on a crossing plaquette have their base on or
        # one step from a face. Check (not merely assume) the incidence set.
        boundary=set()
        for x in E:
            for i in range(4):
                for k in range(4):
                    if k==i: continue
                    for sgn in (-1,1):
                        v=shift(x,i,1); w=shift(x,k,sgn); z=shift(v,k,sgn)
                        if not {v,w,z}<=E: boundary.add((x,i))
        assert len(boundary)<=32*b**3
        assert sum(all(1<=t<b-1 for t in x) for x in E)==(b-2)**4
def posterior_bins():
    # A coarse joint source alphabet A=(s0,s1), exterior Y=s2, fourth
    # variable survives in each fibre. True source has two non-bin coordinates.
    E=list(product(range(2),repeat=4)); t=Q(1,13)
    raw={s:2+3*s[3]*s[2]+s[0]*s[1]+2*s[1]*s[2]+s[0]*s[3] for s in E}
    p={s:Q(w,sum(raw.values())) for s,w in raw.items()}
    a=marginal(p,(0,1)); y=marginal(p,(2,)); ay=marginal(p,(0,1,2))
    q=[lambda s:s[0]+t*(s[2]+2*s[3]),lambda s:s[1]+t*(s[0]*s[3]-s[2])]
    av=Counter(); risk=sum(norm(p,lambda s,i=i: q[i](s)-s[i]) for i in range(2))
    total=Q(0)
    for (z,),pw in y.items():
        post={b:ay[b+(z,)]/pw for b in a}
        nu={s:v*post[s[:2]]/a[s[:2]] for s,v in p.items()}
        assert sum(nu.values())==1 and marginal(nu,(0,1))==post
        N=lcm(*(w.denominator for w in (*post.values(),*nu.values())))
        assert exp_kl(nu,lambda s:nu[s]/p[s],N)==exp_kl(post,lambda b:post[b]/a[b],N)
        for i in range(2):
            target=sum(v*b[i] for b,v in post.items())
            err=expectation(nu,q[i])-target
            e=proj(p,lambda s:q[i](s)-s[i],(0,1))
            assert err==sum(p[s]*e(s) for s in E if s[2]==z)/pw
            total+=pw*err**2
            av[i]+=pw*err
    assert total<=risk and total-sum(v*v for v in av.values())<=total

def grid_spectrum():
    # Ising ring with rational local weights (not Wilson). S pins two opposite
    # sites. Total covariance averaged over translated cuts yields a finite-range
    # PSD minorant simultaneously at all eight frequencies, tested in Q(sqrt 2).
    n=8; E=list(product((-1,1),repeat=n))
    def ge(a,b): # sign of a+b sqrt(2), by integer/rational comparisons alone
        if a>=0 and b>=0: return True
        if a<0 and b<=0: return False
        return a*a>=2*b*b if a>=0 else 2*b*b>=a*a
    c=[(Q(1),Q(0)),(0,Q(1,2)),(0,0),(0,Q(-1,2)),(-1,0),(0,Q(-1,2)),(0,0),(0,Q(1,2))]
    for same in (2,3):
        raw={s:same**sum(s[i]==s[(i+1)%n] for i in range(n)) for s in E}
        p={s:Q(w,sum(raw.values())) for s,w in raw.items()}
        C=[expectation(p,lambda s,j=j:s[0]*s[j]) for j in range(n)]
        g=[proj(p,lambda s,i=i:s[i],(0,4)) for i in range(n)]
        K=[sum(expectation(p,lambda s,i=i,j=j:g[i](s)*g[(i+j)%n](s)) for i in range(n))/n for j in range(n)]
        P=[x-y for x,y in zip(C,K)]
        assert all(P[j]==0 for j in (3,4,5))
        for k in range(n):
            for seq in (P,K,C):
                a=sum(x*c[k*j%n][0] for j,x in enumerate(seq))
                b=sum(x*c[k*j%n][1] for j,x in enumerate(seq))
                assert ge(a,b)

if __name__=="__main__":
    for test in (cutrank,layer,entropy_and_projection,bessel_mass,geometry,posterior_bins,grid_spectrum):
        test(); print(test.__name__, "PASS")
