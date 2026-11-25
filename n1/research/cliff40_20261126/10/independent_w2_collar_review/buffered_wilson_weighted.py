"""CPU exploratory collar residual, identity-link W2, aligned whole-cell halos."""
import sys,itertools as it
from pathlib import Path
from math import isqrt
from fractions import Fraction as F
import numpy as np
from scipy.sparse.linalg import LinearOperator,bicgstab
p=np.array([[0,1],[1,0]],complex); q=np.array([[0,-1j],[1j,0]],complex)
r=np.diag([1,-1]); I=np.eye(4)
gam=[np.kron(p,p),np.kron(p,q),np.kron(p,r),np.kron(q,np.eye(2))]
P={(mu,s):(I-s*g)/2 for mu,g in enumerate(gam) for s in (-1,1)}

def run(h):
    n=3*(2*h+1)
    shape=(n,n,n,n,4)
    whole=(2*h+1,3)*4+(4,)
    even=(1,3,5,7)
    hops=[]
    for mu,s in P:
        a=[slice(None)]*4; b=a[:]
        a[mu]=slice(1,None) if s>0 else slice(0,-1)
        b[mu]=slice(0,-1) if s>0 else slice(1,None)
        hops.append((tuple(a),tuple(b),P[mu,s].T))
    def mv(v):
        u=v.reshape(shape)
        y=4*u+np.broadcast_to(u.reshape(whole).mean(axis=even,keepdims=True),whole).reshape(shape)
        for a,b,p in hops: y[a]-=u[b]@p
        return y.ravel()
    A=LinearOperator((4*n**4,)*2,matvec=mv,dtype=complex)
    allsites="--all" in sys.argv
    certificate="--cert" in sys.argv
    folded=np.zeros((3,)*8,np.int64)
    certrow=np.zeros((3,)*4,np.int64); max_certcol=0
    D=10**12; Dc=10**9; S=10**10
    ceildiv=lambda a,b:(a+b-1)//b
    up_sqrt=lambda a:isqrt(a)+(isqrt(a)**2!=a)
    inputs=it.product(range(n//2-1,n//2+2),repeat=4) if allsites else ((n//2+1,)*k+(n//2,)*(4-k) for k in range(5))
    row=np.zeros((3,)*4); columns=[]; maxerr=0
    for x in inputs:
        vec=np.zeros(shape+(4,),complex); err=0
        for j in range(4):
            b=np.zeros(shape,complex);b[x+(j,)]=1
            v,info=bicgstab(A,b.ravel(),rtol=2e-11,maxiter=800)
            if info: raise RuntimeError((h,x,j,info))
            err=max(err,np.linalg.norm(mv(v)-b.ravel()))
            vec[...,j]=v.reshape(shape)
        vals=[]
        if certificate:
            vr=np.rint(vec.real*D).astype(np.int64); vi=np.rint(vec.imag*D).astype(np.int64)
            # Exact compressed stencil, denominator 162: Wilson hops are
            # Gaussian integers / 2; full-cell Q Gram is scalar 1/81.
            assert max(np.abs(vr).max(),np.abs(vi).max())<D*4
            wshape=whole+(4,)
            er=648*vr+2*np.broadcast_to(vr.reshape(wshape).sum(axis=even,keepdims=True),wshape).reshape(vr.shape)
            ei=648*vi+2*np.broadcast_to(vi.reshape(wshape).sum(axis=even,keepdims=True),wshape).reshape(vi.shape)
            for a,b,p in hops:
                pr=np.rint(p.real*2).astype(np.int64); pi=np.rint(p.imag*2).astype(np.int64)
                er[a]-=81*np.einsum("...ij,ik->...kj",vr[b],pr)
                er[a]+=81*np.einsum("...ij,ik->...kj",vi[b],pi)
                ei[a]-=81*np.einsum("...ij,ik->...kj",vr[b],pi)
                ei[a]-=81*np.einsum("...ij,ik->...kj",vi[b],pr)
            er[x]-=162*D*np.eye(4,dtype=np.int64)
            # Sum Python integer squares, guarding np residual square.
            assert max(np.abs(er).max(),np.abs(ei).max())<10**7
            assert er.size*2*max(int(np.abs(er).max()),int(np.abs(ei).max()))**2<2**62
            errnum=up_sqrt(int(np.sum(er*er)+np.sum(ei*ei)))
            perturb=ceildiv(108*errnum*S,162*D)+ceildiv(4*S,Dc)
            ccol=0

        for mu,s in P:
            edge=np.take(vec,0 if s<0 else n-1,axis=mu)
            out=np.einsum('ab,...bc->...ac',P[mu,s],edge)
            v=np.linalg.norm(out,ord=2,axis=(-2,-1))
            vals.extend(v.ravel())
            if certificate:
                # Rounded face source, then exact rank-two projector.
                ar=np.rint(edge.real*Dc).astype(np.int64); ai=np.rint(edge.imag*Dc).astype(np.int64)
                pr=np.rint(P[mu,s].real*2).astype(np.int64); pi=np.rint(P[mu,s].imag*2).astype(np.int64)
                br=pr@ar-pi@ai; bi=pr@ai+pi@ar
                assert max(np.abs(br).max(),np.abs(bi).max())<2**28
                tr=lambda a:np.swapaxes(a,-2,-1)
                gr=br@tr(br)+bi@tr(bi); gi=bi@tr(br)-br@tr(bi)
                tr1=np.trace(gr,axis1=-2,axis2=-1)
                caps=[]
                for t,g,d in zip(tr1.flat,gr.reshape(-1,16),gi.reshape(-1,16)):
                    t=int(t); tr2=sum(int(y)**2 for y in g)+sum(int(y)**2 for y in d)
                    disc=2*tr2-t*t
                    assert disc>=0
                    # lambda_max(G)=(trace+sqrt(discriminant))/2, with rank<=2.
                    sig=up_sqrt(ceildiv(t+up_sqrt(disc),2))
                    caps.append(ceildiv(sig*S,2*Dc)+perturb)
                vals_cert=np.array(caps,np.int64).reshape(v.shape)
                ccol+=int(vals_cert.sum())
            if allsites:
                ix=[np.arange(n)%3 for _ in range(4)]
                ix[mu]=np.array([-1 if s<0 else n])%3
                np.add.at(row,np.ix_(*ix),np.expand_dims(v,mu))
                if certificate:
                    np.add.at(certrow,np.ix_(*ix),np.expand_dims(vals_cert,mu))
                    dst=folded[(slice(None),)*4+tuple(u%3 for u in x)]
                    np.add.at(dst,np.ix_(*ix),np.expand_dims(vals_cert,mu))
        if certificate: max_certcol=max(max_certcol,ccol)
        # Distinct face collars when patches are hypercubes, so no duplicate output site.
        columns.append(float(sum(vals)))
        maxerr=max(maxerr,err)
        if not allsites: print(h,x,"merged absolute column",columns[-1],"largest",float(max(vals)),"solve error",err,flush=True)
    if allsites: print(h,len(columns),"max col",max(columns),"max row",float(row.max()),"solve error",maxerr,flush=True)
    if allsites and certificate:
        a=F(max_certcol,S); b=F(int(certrow.max()),S)
        print("certificate",h,a,b,"product",a*b,float(a*b),flush=True)
        if h==1:
            assert a*b < 1
            A=folded.reshape(81,81)
            assert np.array_equal(A.sum(axis=1),certrow.ravel())
            assert int(A.sum(axis=0).max())==max_certcol
            # Floating proposal only. Positive rational weights are verified by integers.
            Af=A.astype(float)/S
            rho=max(abs(np.linalg.eigvals(Af)))
            trial=min(0.99,float(rho)+0.015)
            v=np.linalg.solve(np.eye(81)-Af/trial,np.ones(81))
            W=[int(round(a*10**8)) for a in v]
            assert min(W)>0
            quotient=[F(sum(int(a)*b for a,b in zip(row,W)),S*w) for row,w in zip(A,W)]
            exact=max(quotient)
            assert exact<1
            print("weighted",str(exact),float(exact),"w range",min(W),max(W),"worst output",int(np.argmax(quotient)),flush=True)
            np.savez(str(Path(__file__).resolve().parent / "weighted_W2_identity_certificate.npz"),A=A,scale=S,weights=np.array(W,np.int64))
for h in map(int,[a for a in sys.argv[1:] if not a.startswith("--")] or [0,1]):
    run(h)
