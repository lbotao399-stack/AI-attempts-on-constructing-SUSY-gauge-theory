"""Stage30 E07 pointwise only; normalized Pfaffian branch fixed by m>0."""
import itertools as it
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.linalg import expm

n=3
m=1/2592
coupling=1.
sites=list(it.product(range(n),repeat=4))
sid={x:i for i,x in enumerate(sites)}
N=12*len(sites)
p=np.array([[0,1],[1,0]],complex)
q=np.array([[0,-1j],[1j,0]],complex)
r=np.diag([1,-1]).astype(complex)
pauli=np.array([p,q,r])
gen=-.5j*pauli
gam=[np.kron(p,p),np.kron(p,q),np.kron(p,r),np.kron(q,np.eye(2))]
C=gam[0]@gam[2]
Ci=np.linalg.inv(C)
Cfull=sp.kron(sp.eye(len(sites)),np.kron(C,np.eye(3)),format="csc")
Cifull=sp.kron(sp.eye(len(sites)),np.kron(Ci,np.eye(3)),format="csc")
def cblock(x): return slice(12*sid[x],12*(sid[x]+1))
def step(x,mu,s): return tuple((v+(s if i==mu else 0))%n for i,v in enumerate(x))
def seam(x, mu): return -1 if mu==0 and x[0]==n-1 else 1
def ad(U): return np.einsum("aij,jk,bkl,li->ab",pauli,U,pauli,U.conj().T).real/2
adgen=np.array([[[-2*np.trace(Ta@(Tb@Tc-Tc@Tb)).real for Tc in gen] for Ta in gen] for Tb in gen])

rng=np.random.default_rng(39338)
Us={(x,mu):expm(np.einsum("a,aij->ij",rng.normal(0,.21,3),gen)) for x in sites for mu in range(4)}
x=(0,0,0,0); y=(1,1,1,1)
def val(lu):
    log=np.log(np.abs(lu.U.diagonal())).sum()
    return log
def sparse_max(M): return max(np.abs(M.data),default=0)

def pf_phase_log(M):
    # Pivoted skew elimination: fully ordered Pfaffian, not sqrt(det).
    A=np.array(M,copy=True); z=1.; log=0.
    for k in range(0,len(A),2):
        j=k+1+np.abs(A[k,k+1:]).argmax()
        if j!=k+1:
            A[[j,k+1],:]=A[[k+1,j],:]
            A[:,[j,k+1]]=A[:,[k+1,j]]
            z=-z
        t=A[k,k+1]
        if abs(t)<1e-14: return 0.,-np.inf
        z*=t/abs(t); log+=np.log(abs(t))
        u,v=A[k,k+2:],A[k+1,k+2:]
        A[k+2:,k+2:]+=(np.outer(v,u)-np.outer(u,v))/t
    return z,log

def run(U, explicit_pf=False):
    W={e:ad(u) for e,u in U.items()}
    D=sp.eye(N,format="lil",dtype=complex)*(m+4)
    Q=np.zeros((12,N),complex)
    I=np.eye(4)
    # One full 3^4 cell, root (0,0,0,0); shortest fixed increasing-axis forest.
    for z in sites:
        end=(0,)*4; T=np.eye(3)
        for mu,j in enumerate(z):
            for _ in range(j):
                T=T@W[end,mu]*seam(end,mu)
                end=step(end,mu,1)
        Q[:,cblock(z)]=np.kron(I,T)/9
        for mu in range(4):
            zz=step(z,mu,1); A=seam(z,mu)*W[z,mu]
            D[cblock(z),cblock(zz)] += sp.csr_matrix(-np.kron((I-gam[mu])/2,A))
            D[cblock(zz),cblock(z)] += sp.csr_matrix(-np.kron((I+gam[mu])/2,A.T))
    D=D.tocsc(); L=D+sp.csc_matrix(Q.conj().T@Q)
    assert np.max(np.abs(Q@Q.T-np.eye(12)))<4e-15
    AD=Cfull@D
    assert sparse_max(AD+AD.T)<2e-15
    ld,lL=splu(D),splu(L)
    Dp=3*np.eye(12)-3*Q@lL.solve(Q.conj().T)
    Cp=np.kron(C,np.eye(3))
    Kp=np.linalg.solve(Cp@Dp,np.eye(12))
    pc_log=np.linalg.slogdet(Dp)[1]/2
    combined=-6*np.log(3)+val(lL)/2+pc_log
    phys=val(ld)/2
    assert abs(phys-combined)<2e-12

    def forward(z,mu,s):
        return U[z,mu] if s==1 else U[step(z,mu,-1),mu].conj().T
    def clover(z):
        row=np.zeros((4,N),complex); h=np.zeros((4,3,4),complex)
        for mu,nu in it.combinations(range(4),2):
            loop=((mu,1),(nu,1),(mu,-1),(nu,-1))
            cur=np.zeros((2,2),complex)
            for j in range(4):
                site=z; V=np.eye(2,dtype=complex)
                for k,s in loop[j:]+loop[:j]:
                    V=V@forward(site,k,s)
                    site=step(site,k,s)
                assert z==site
                cur+=(V-V.conj().T)/8
            f=np.array([-2*np.trace(a@cur).real for a in gen])
            h+=np.einsum("ij,a->iaj",gam[mu]@gam[nu],f)
        row[:,cblock(z)]=h.transpose(0,2,1).reshape(4,12)
        return row
    hx,hy=clover(x),clover(y)

    # Lifted K restricted to x and its signed neighbors, in canonical order.
    near=sorted({x,*[step(x,i,s) for i in range(4) for s in [1,-1]]})
    ind=np.concatenate([np.arange(cblock(z).start,cblock(z).stop) for z in near])
    col=Cifull[:,ind].toarray()
    Ks=lL.solve(col)[ind,:]
    assert np.max(np.abs(Ks+Ks.T))<3e-14
    cubic=np.zeros((4,N),complex)
    for mu in range(4):
        for which in [1,-1]:
            z=x if which==1 else step(x,mu,-1)
            zz=step(z,mu,1)
            w=W[z,mu]; s=seam(z,mu)
            ni=(near.index(z),near.index(zz))
            idx=np.r_[np.arange(12*ni[0],12*(ni[0]+1)),np.arange(12*ni[1],12*(ni[1]+1))]
            ix=np.arange(12*near.index(x),12*(near.index(x)+1))
            ixg=np.concatenate([np.arange(cblock(t).start,cblock(t).stop) for t in (z,zz)])
            for a in range(3):
                be=[(a,1)] if which==1 else [(b,w.T[a,b]) for b in range(3)]
                T=np.zeros((24,24),complex)
                for b,v in be:
                    T[:12,12:]+=v*np.kron(-C@(I-gam[mu])/2,s*adgen[b]@w)
                    T[12:,:12]+=v*np.kron(-C@(I+gam[mu])/2,-s*w.T@adgen[b])
                assert np.max(np.abs(T+T.T))<3e-15
                bvec=np.zeros((4,12),complex); bvec[:,a::3]=gam[mu]
                Ksub=Ks[np.ix_(ix,idx)]
                cubic[:,ixg]+=bvec@(Ksub@(T-T.T))
                cubic[:,cblock(x)]+=bvec*np.sum(T*Ks[np.ix_(idx,idx)])
    cubic*=coupling**2/4

    def measure(hx):
        Kfine=lL.solve(np.asarray(Cifull@hy.T))
        r1=np.sqrt(3)*hx@lL.solve(Q.conj().T)
        r2=np.sqrt(3)*hy@lL.solve(Q.conj().T)
        fine=hx@Kfine
        retained=r1@Kp@r2.T
        direct=hx@ld.solve(np.asarray(Cifull@hy.T))
        assert np.max(np.abs(fine+retained-direct))<2e-12
        return fine,retained,direct
    a=measure(hx); b=measure(cubic)
    if explicit_pf:
        A=AD.toarray()
        ph,lb=pf_phase_log(A)
        ph_c,_=pf_phase_log(np.kron(C,np.eye(3)))
        assert abs(ph/ph_c**len(sites)-1)<1e-12 and abs(lb-phys)<2e-12
        i,j=np.unravel_index(np.abs(a[2]).argmax(),a[2].shape)
        checks=[]
        for term,part in ((hx,a),(cubic,b)):
            rows=np.stack([term[i],hy[j]])
            M=np.zeros((N+2,N+2),complex)
            M[:N,:N]=A; M[:N,N:]=rows.T; M[N:,:N]=-rows
            p2,l2=pf_phase_log(M)
            rel=p2/ph*np.exp(l2-lb)
            checks.append(abs(rel-part[2][i,j]))
        assert max(checks)<2e-12
        print("direct augmented ordered Pfaffian minor errors",*checks)
    return a,b,phys,np.linalg.norm(cubic)
a,b,logpf,rnorm=run(Us,True)
flat={(x,mu):np.eye(2) for x in sites for mu in range(4)}
assert run(flat)[3]<5e-14
print("3^4 actual thermal sites; signed PF log magnitude positive branch",logpf)
print("curvature comparator split norms",*[np.linalg.norm(o) for o in a])
print("cubic one-internal-pair split norms",*[np.linalg.norm(o) for o in b])
ij=np.unravel_index(np.abs(a[2]).argmax(),a[2].shape)
print("selected polarity",ij,"comparator",a[2][ij],"cubic",b[2][ij],"ratio",b[2][ij]/a[2][ij])

# Change color gauge nontrivially at every fine site, leave no source in old frame.
H={z:expm(np.einsum("a,aij->ij",rng.normal(0,.5,3),gen)) for z in sites}
Ug={(z,mu):H[z]@u@H[step(z,mu,1)].conj().T for (z,mu),u in Us.items()}
ag,bg,pfg,_=run(Ug)
err=max(np.max(np.abs(u-v)) for u,v in zip(a+b,ag+bg))
assert abs(logpf-pfg)<2e-12 and err<2e-12
print("gauge-frame invariance error",err)
c_one=b[2][ij]/a[2][ij]
c_all=np.vdot(a[2],b[2])/np.vdot(a[2],a[2])
print("held-out relative tensor residual",np.linalg.norm(b[2]-c_one*a[2])/np.linalg.norm(b[2]))
print("best-complex-scalar relative tensor residual",np.linalg.norm(b[2]-c_all*a[2])/np.linalg.norm(b[2]))
