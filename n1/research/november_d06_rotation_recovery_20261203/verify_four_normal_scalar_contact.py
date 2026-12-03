"""Exact finite controls of the four-normal scalar excess and seam algebra.
Flat N=3 Fourier fixtures test the actual free Wilson spin/color scalar
symbols, not the interacting strict-subpole estimates.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import comb
import sympy as sp

rng=Random(304306)
P=[(Q(1),Q(0)),(Q(-1,2),Q(3,4)),(Q(-1,2),Q(3,4))]
A=[(Q(1,2),Q(3,4)),(Q(-1),Q(0)),(Q(1,2),Q(3,4))]
N=3
V=N**4
hs=list(product((-1,0,1),repeat=3))
def fourier(seam,m):
    x=1+m
    spectra=list(product(*[A if s==-1 else P for s in seam]))
    den=[((m+sum(1-c for c,_ in mode)),sum(v for _,v in mode)) for mode in spectra]
    L=[b*b+v for b,v in den]
    read=[6*b/l for (b,v),l in zip(den,L)]
    r=x*sum(read)/V
    coeffs=[]
    marked=0
    for nu in range(4):
        axes=[i for i in range(4) if i!=nu]
        spatial=list(product(*[A if seam[i]==-1 else P for i in axes]))
        B=[x+sum(1-c for c,_ in mode) for mode in spatial]
        K={}
        for h in hs:
            bh=sum(sp.prod(mode[j][0] if hj else 1 for j,hj in enumerate(h))/b
                   for mode,b in zip(spatial,B))/len(spatial)
            cosprod=[sp.prod(mode[i][0] if hj else 1 for i,hj in zip(axes,h)) for mode in spectra]
            gh=sum(v*c for v,c in zip(read,cosprod))/V
            K[h]=x*x*bh*gh
            p0,p1=Q(1),Q(0)
            for (b,_),l,c in zip(den,L,cosprod):
                H=bh*c
                p0,p1=p0*l**3,p1*l**3+p0*6*b*H*l**2
            assert x*x*p1/(V*p0)==K[h]
            marked+=1
        c=r-sum(K.values())
        b=[[sum(K[h]*h[i]*h[j] for h in hs)/(2*x*x)
            for j in range(3)] for i in range(3)]
        assert all(K[h]==K[tuple(-z for z in h)] for h in hs)
        mat=[[Q(0) for _ in range(4)] for _ in range(4)]
        for i,j in product(range(3),repeat=2):
            mat[axes[i]][axes[j]]=b[i][j]
        coeffs.append((c,mat))
        sites=list(product(range(3),repeat=3))
        f={y:Q(rng.randrange(-3,4),2) for y in sites}
        g={y:Q(rng.randrange(-3,4),3) for y in sites}
        root=lambda y,h:tuple((yi+hi)%3 for yi,hi in zip(y,h))
        E=r*sum(f[y]*g[y] for y in sites)-sum(
            K[h]*f[y]*g[root(y,h)] for y,h in product(sites,hs))
        cross=c*sum(f[y]*g[y] for y in sites)+sum(
            K[h]*(f[y]-f[root(y,h)])*(g[y]-g[root(y,h)])
            for y,h in product(sites,hs))/2
        assert E==cross
    return coeffs,marked

def parity():
    count=0
    for b1,b2,sign in product((Q(2591,2592),Q(2593,2592),Q(4)),repeat=3):
        w=b1*b2+sign/13
        for s in (-1,1):
            p=(w-s)**6
            trace=sum(comb(6,k)*w**k*((-1)**(6-k) if s==1 else 1)
                      for k in range(7))
            mark=sum(k*comb(6,k)*w**k*((-1)**(6-k) if s==1 else 1)
                     for k in range(7))
            assert trace==p
            assert mark==6*w*(w-s)**5
            count+=1
    return count

def taylor():
    s,t,d=sp.symbols("s t d")
    J=Q(1,12)+Q(1,12)+2*Q(1,4)**2
    assert J/2==Q(7,48)
    J2=Q(1,3)+Q(1,3)+2*Q(1,2)**2
    assert J2/2==Q(7,12)
    count=0
    for i,j in product(range(5),repeat=2):
        if i+j>4:continue
        F=s**i*t**j
        D=sp.diff(F,s,t)
        corners=lambda h,c:F.subs({s:c,t:c})+F.subs({s:c+h,t:c+h})-F.subs({s:c,t:c+h})-F.subs({s:c+h,t:c})
        mid=sp.expand(corners(d,-d/2)-d*d*D.subs({s:0,t:0}))
        paired=sp.expand((corners(d,0)+corners(-d,0))/2-d*d*D.subs({s:0,t:0}))
        assert all(sp.expand(p).coeff(d,k)==0 for p in (mid,paired) for k in range(4))
        count+=1
    return count

def seam_resolvent():
    count=0
    for n,b in product((5,6,9),(Q(4),Q(6),Q(9))):
        T=sp.zeros(n)
        for i in range(n-1): T[i,i+1]=1
        T[n-1,0]=1
        S=T.copy();S[n-1,0]=-1
        k=n//2
        W=sp.diag(*[1 if i<=k else -1 for i in range(n)])
        S=W*S*W
        assert S[k,k+1]==-1 and S[n-1,0]==1
        B=b*sp.eye(n)-T-T.T
        C=b*sp.eye(n)-S-S.T
        H=B.inv();G=C.inv()
        assert G-H==G*(B-C)*H
        Pseam=sp.zeros(n)
        Pseam[k,k]=Pseam[k+1,k+1]=1
        assert B-C==Pseam*(B-C)*Pseam
        count+=1
    return count

if __name__=="__main__":
    marks=0
    anisotropic=0
    for m in (Q(-1,2592),Q(1,2592),Q(1,7)):
        coeff,mc=fourier((-1,-1,-1,-1),m);marks+=mc
        c0=coeff[0][0]; b0=coeff[0][1][1][1]
        assert b0!=0
        for nu,(c,B) in enumerate(coeff):
            assert c==c0
            assert all(B[i][j]==(b0 if i==j and i!=nu else 0) for i,j in product(range(4),repeat=2))
        assert all(sum(B[i][j] for _,B in coeff)/4==(3*b0/4 if i==j else 0) for i,j in product(range(4),repeat=2))
        coeff,mc=fourier((-1,1,1,1),m);marks+=mc
        assert any(c!=coeff[0][0] for c,_ in coeff[1:])
        anisotropic+=1
    print("flat marked Pf derivatives",marks,"one-AP anisotropy controls",anisotropic)
    print("ordinary/parity closure",parity(),"Taylor degree controls",taylor(),"moved-seam inverse identities",seam_resolvent())
