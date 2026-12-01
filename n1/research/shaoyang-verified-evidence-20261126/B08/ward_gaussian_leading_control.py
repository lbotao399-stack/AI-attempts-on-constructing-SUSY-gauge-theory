"""Finite angular/Gaussian PR81 normalization controls (numerical, not intervals)."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from math import factorial
import argparse
import sys
import numpy as np

# The ordinary script path remains usable in isolated Python mode.
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ward_finite_tree_interval import contractions

PLANES=list(combinations(range(4),2))
def angular_check():
    # Independent deterministic cubature of all four projective longest-row faces.
    x,w=np.polynomial.legendre.leggauss(24)
    idx=np.array(list(product(range(len(x)),repeat=3)))
    z=x[idx]
    weights=np.prod(w[idx],axis=1)/(1+np.sum(z*z,axis=1))**2
    complete=np.zeros((6,6))
    for root in range(4):
        l=np.insert(z,root,1.,axis=1)
        mat=np.zeros((len(z),6,4))
        for a,(i,j) in enumerate(PLANES):
            mat[:,a,j]=l[:,i]
            mat[:,a,i]=-l[:,j]
        complete += np.einsum("p,pai,pbi->ab",weights/np.sum(l*l,axis=1),mat,mat)
    assert abs(weights.sum()-np.pi**2/4)<1e-12
    complete/=4*weights.sum()
    assert np.max(np.abs(complete-np.eye(6)/2))<1e-12
    print("Angular projector check: integral pi²/4 per face, mean Pi = I/2")

def tree(N,m,traces,harmonic=True):
    ld=np.longdouble; cd=np.clongdouble
    pi=np.arccos(ld(-1)); i=cd(1j)
    q=2*pi*np.arange(N,dtype=ld)/N
    qf=q+pi/N
    labels=list(combinations_with_replacement(range(N//2+1),3))
    weight=[]
    for jj in labels:
        mu=6
        for a in set(jj):mu//=factorial(jj.count(a))
        mu*=2**sum(0<x<N//2 for x in jj)
        weight.append(mu)
    assert sum(weight)==N**3
    times=np.arange(N//3-1,N//3+2)
    phase_b=np.exp(i*times[:,None]*q[None,:])/N
    phase_f=np.exp(i*times[:,None]*qf[None,:])/N
    result=np.zeros((3,6),dtype=ld)
    for lo in range(0,len(labels),64):
        ix=np.asarray(labels[lo:lo+64],dtype=int)
        k=q[ix]
        # Direct real-axis periodic sum, without integrating the poles.
        B=len(ix)
        points=np.empty((B,N,4),dtype=ld)
        points[:,:,0]=q[None,:]
        points[:,:,1:]=k[:,None,:]
        wave=2*np.sin(points/2); hh=np.cos(points/2)
        norm2=np.sum(wave*wave,axis=2)
        nonzero=norm2>0
        norm2=np.where(nonzero,norm2,1)
        rows=np.zeros((B,N,6,4),dtype=ld)
        for a,(x,y) in enumerate(PLANES):
            rows[:,:,a,y]=hh[:,:,x]*hh[:,:,y]*wave[:,:,x]
            rows[:,:,a,x]=-hh[:,:,x]*hh[:,:,y]*wave[:,:,y]
        gram=(rows@np.swapaxes(rows,-2,-1))*(3*nonzero/norm2)[:,:,None,None]
        X=np.einsum("tq,pqab->ptab",phase_b,gram,optimize=False)
        if lo==0:
            # Angular commutator covariance is a 1/N addition for zero spatial mode.
            if harmonic: X[0]+=np.eye(6,dtype=ld)[None,:,:]/N
            # independent exact separated-time contact check
            expected=np.diag(([-2]*3+[1]*3) if harmonic else ([-3]*3+[0]*3))[None,:,:]/ld(N)
            assert np.max(np.abs(X[0]-expected))<ld("1e-16")
        # Direct antiperiodic time sum, opposite spatial momentum.
        b=1+m+np.sum(1-np.cos(k),axis=1)
        den=2*b[:,None]*(1-np.cos(qf))[None,:]+((b-1)**2+np.sum(np.sin(k)**2,axis=1))[:,None]
        f=np.empty((B,N,5),dtype=cd)
        f[:,:,0]=(b[:,None]-np.cos(qf)[None,:])/den
        f[:,:,1]=-i*np.sin(qf)[None,:]/den
        f[:,:,2:]=i*np.sin(k)[:,None,:]/den[:,:,None]
        Y=np.einsum("tq,pqk->ptk",phase_f,f,optimize=False)
        pp=np.array(weight[lo:lo+B],dtype=ld)
        for channel,terms in enumerate(traces):
            for a,bb,k,coef in terms:
                result[:,channel]+=coef*np.einsum("p,pt,pt->t",pp,X[:,:,a,bb],Y[:,:,k],optimize=False).real
    cv=N*result[1,:2]
    deriv=N*N*(result[2,2:]-result[0,2:])/2
    c1,c2=cv; a,b,s,t=deriv
    return np.r_[cv,deriv], c1*b-c2*a, t*a-s*b

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--periods",nargs="+",type=int,default=[42])
    args=p.parse_args()
    angular_check()
    tr=contractions()
    # Archive values are rounded displays from the independent outward pole
    # enclosure of ward_finite_tree_interval*.log. This test does not replace
    # that enclosure or claim floating point zero as a theorem.
    expected={
      42:[("8178.82706233494689256569","-41.71842713238482545805"),
          ("8172.63006844529795220035","91.70486578172445396328"),
          ("8166.11727408786249283765","224.86866066934147232978")],
    }
    for N in args.periods:
        for m0 in (-1,0,1):
            m=np.longdouble(m0)/2592
            vals,D,H=tree(N,m,tr)
            print(f"N={N}, m={m0}/2592: D*={D:.16g} H*={H:.16g} NF={H/D:.16g}")
            print("  six N-normalized leading channels:", [f"{x:.16g}" for x in vals])
            if N in expected:
                DR,HR=map(np.longdouble,expected[N][m0+1])
                assert abs(D-DR)<np.longdouble("2e-9")
                assert abs(H-HR)<np.longdouble("2e-9")
            if N==42 and m0==-1:
                bad,_,_=tree(N,m,tr,harmonic=False)
                shift=np.max(np.abs(vals-bad))
                print("  omit angular harmonic: max leading channel change", f"{shift:.12g}")
                assert shift>np.longdouble("0.05")

if __name__=="__main__": main()
