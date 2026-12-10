"""Finite native AP Wilson polynomial identities, exact arithmetic mod 1009.
No numerical approximation to expectations or claim about spectral uniformity."""
import numpy as np
from itertools import product
p=1009
I=next(n for n in range(2,p) if n*n%p==p-1)
inv2=pow(2,-1,p); inv4=pow(4,-1,p)
def mul(a,b):return (a@b)%p
def inv(a):
    n=len(a); a=np.column_stack((a%p,np.eye(n,dtype=np.int64)))
    for j in range(n):
        i=j+np.flatnonzero(a[j:,j])[0]
        if i!=j:a[[i,j]]=a[[j,i]]
        a[j]=a[j]*pow(int(a[j,j]),-1,p)%p
        col=a[:,j].copy();col[j]=0
        a=(a-col[:,None]*a[j])%p
    return a[:,n:]
def eq(a,b):return np.all((a-b)%p==0)
def nz(a):return np.any(a%p!=0)
def eye(n):return np.eye(n,dtype=np.int64)
def diag(*blocks):
    n=sum(len(t) for t in blocks);a=np.zeros((n,n),dtype=np.int64);i=0
    for b in blocks:a[i:i+len(b),i:i+len(b)]=b;i+=len(b)
    return a
def tr(m):return int(np.trace(m)%p)
rng=np.random.default_rng(11835)
E=np.array([[0,1],[-1,0]],dtype=np.int64);z=E*0
sx=np.array([[0,1],[1,0]],dtype=np.int64);sy=np.array([[0,-I],[I,0]],dtype=np.int64);sz=np.diag([1,-1])
pa=[sx,sy,sz]
gs=[np.block([[z,I*h],[-I*h,z]])%p for h in pa]
gsc=[np.block([[z,(-I)*h],[I*h,z]])%p for h in [sx,-sy,sz]]
C=np.block([[z,E],[E,z]])
G0=np.diag([1,1,-1,-1])
P=np.diag([1,1,0,0]);Q=eye(4)-P
kron=np.kron
ns=2;nt=6
sites=list(product(range(ns),repeat=3)); idx={x:i for i,x in enumerate(sites)}; d=3*len(sites); n=d*4
P=kron(P,eye(d));Q=kron(Q,eye(d));C=kron(C,eye(d)); G0=kron(G0,eye(d))
def sharp(x):return -mul(mul(C,x.T),C)%p
g5=G0.copy()
for h in gs:g5=mul(g5,kron(h,eye(d)))
g5c=G0.copy()
for h in gsc:g5c=mul(g5c,kron(h,eye(d)))
def bf(xc):return -mul(mul(mul(mul(g5,C),xc),C),g5)%p
assert eq(g5,g5c) and eq(bf(P),P) and eq(bf(Q),Q)
grot=np.array([[0,-1,0],[1,0,0],[0,0,1]],dtype=np.int64)
hrot=np.array([[0,0,1],[1,0,0],[0,1,0]],dtype=np.int64)
assert nz(grot@hrot-hrot@grot)
rots=[(np.linalg.matrix_power(grot,i)@np.linalg.matrix_power(hrot,j)) for i,j in product(range(4),range(3))]
def rot():return rots[rng.integers(len(rots))]
def trans(axis):
    a=np.zeros((d,d),dtype=np.int64)
    for i,x in enumerate(sites):
        y=list(x); y[axis]=(y[axis]+1)%ns;j=idx[tuple(y)]
        a[3*i:3*i+3,3*j:3*j+3]=(-1 if x[axis]==ns-1 else 1)*rot()
    return a
U=[kron(eye(4),diag(*(rot() for _ in sites)))*(-1 if t==nt-1 else 1) for t in range(nt)]
mass=(-pow(37,-1,p))%p;L=[];EE=[];B=[];LC=[];BC=[]
for t in range(nt):
    l=(4+mass)*eye(n); bare=(4+mass)*eye(d); bs=[];bc=[];lc=l.copy()
    for j in range(3):
        shift=trans(j); ts=kron(eye(4),shift); g=kron(gs[j],eye(d))
        pm=((eye(n)-g)*inv2)%p;pp=eye(n)-pm
        # Single anchored spatial bond at this time.
        fbase=np.zeros((d,d),dtype=np.int64);fbase[:3,:3]=eye(3); f=kron(eye(4),fbase)
        l=(l-mul(pm,ts)-mul(pp,ts.T))%p
        gc=kron(gsc[j],eye(d));pmc=(eye(n)-gc)*inv2%p;ppc=(eye(n)-pmc)%p
        lc=(lc-mul(pmc,ts)-mul(ppc,ts.T))%p
        bc.append((mul(mul(ppc,ts.T),f)-mul(mul(pmc,f),ts))%p)
        bare=(bare-inv2*(shift+shift.T))%p
        bs.append((mul(mul(pp,ts.T),f)-mul(mul(pm,f),ts))%p)
    e=np.zeros((n,n),dtype=np.int64); e[:2*d,:2*d]=kron(eye(2),inv(bare))
    assert eq(mul(mul(P,l),P)[:2*d,:2*d],kron(eye(2),bare)) and eq(sharp(l),l)
    assert eq(mul(P,mul(l,e)),P) and eq(mul(mul(e,l),P),P)
    L.append(l);EE.append(e);B.append(bs);LC.append(lc);BC.append(bc);assert eq(bf(lc),l) and eq(bf(e),e)
tests=0;nonzero_res=0;nontrivial=0
for t in range(nt):
    i=t;j=(t+1)%nt; u=U[t]
    for s in range(3):
        for side in (0,1):
            J=mul(mul(B[i][s],P),u) if side==0 else mul(mul(P,u),B[j][s])
            J=J*inv4%p
            jc=(mul(mul(BC[i][s],P),u) if side==0 else mul(mul(P,u),BC[j][s]))*inv4%p
            assert eq(bf(jc),J)
            rc=mul(LC[i],EE[i]);rrc=mul(EE[j],LC[j])
            R=mul(L[i],EE[i]); Rr=mul(EE[j],L[j])
            au=mul(EE[i],J)
            alsharp=mul(mul(eye(n)-R,J),EE[j])
            al=sharp(alsharp)
            rem=mul(mul(eye(n)-R,J),eye(n)-Rr)
            assert eq(au,bf(mul(EE[i],jc)))
            assert eq(al,bf(sharp(mul(mul(eye(n)-rc,jc),EE[j]))))
            assert eq(rem,bf(mul(mul(eye(n)-rc,jc),eye(n)-rrc)))
            assert eq(J,mul(L[i],au)+mul(alsharp,L[j])+rem)
            assert eq(mul(P,au),au) and eq(mul(Q,al),al)
            assert eq(rem,mul(mul(Q,rem),Q))
            assert not nz(mul(mul(Q,U[(t-1)%nt]),au))
            assert not nz(mul(mul(P,U[(t+1)%nt].T),al))
            G=mul(Q,R); V=mul(Rr,Q)
            expected=-mul(mul(mul(mul(Q-G,B[i][s]),P),u),V) if side==0 else -mul(mul(mul(mul(G,u),P),B[j][s]),Q-V)
            assert eq(rem,expected*inv4); nonzero_res+=int(nz(rem))
            # Fock inner pair at upper bond: lambda_l^T C row P- = bar_l; P-lambda_r = psi_r.
            # Both orientations/gauge/time seams checked above. Test both adjacent gauge reattachments.
            ha_i=mul(mul(Q,u),al);ha_j=mul(mul(P,u.T),au)
            assert eq(ha_i+sharp(ha_i),sharp(ha_i+sharp(ha_i)))
            assert eq(ha_j+sharp(ha_j),sharp(ha_j+sharp(ha_j)))
            nontrivial+=int(nz(ha_i)+nz(ha_j)>0)
            tests+=1
assert nonzero_res and nontrivial
# A real-lattice matrix input reduced modulo the prime gives genuine polynomial EOM/Wick checks
# on the times t=1,2 in the same AP Wilson field. Compute contractions as traces.
t=1;j=t+1;u=U[t];J=mul(mul(B[t][0],P),u)*inv4%p
A=np.zeros((n*nt,n*nt),dtype=np.int64);K=A.copy();Jbig=A.copy();As=A.copy()
sl=lambda i:slice(n*i,n*(i+1))
for i in range(nt):
    k=(i+1)%nt;K[sl(i),sl(k)]=mul(Q,U[i])
    K[sl(k),sl(i)]=mul(P,U[i].T)
R=mul(L[t],EE[t]); A[sl(t),sl(j)]=mul(EE[t],J)
A[sl(j),sl(t)]=sharp(mul(mul(eye(n)-R,J),EE[j]))
As[sl(t),sl(j)]=sharp(A[sl(j),sl(t)]);As[sl(j),sl(t)]=sharp(A[sl(t),sl(j)])
Jbig[sl(t),sl(j)]=J;Jbig[sl(j),sl(t)]=sharp(J)
Lb=diag(*L);D=(Lb-K)%p;Di=inv(D)
HA=(mul(K,A)+mul(As,K))%p
assert tr(A)==0 and all(not nz(HA[sl(i),sl(k)]) for i,k in product(range(nt),repeat=2) if i!=k)
EOM=(mul(D,A)+mul(As,D))%p
res=Jbig-HA-EOM
assert eq(res[sl(t),sl(j)],mul(mul(Q,res[sl(t),sl(j)]),Q))
assert eq(res[sl(j),sl(t)],sharp(res[sl(t),sl(j)]))
# At overlapping raw source: <Q(EOM)Q(J)> = <Q(A^sharp J+JA)> - Tr A <Q(J)>.
# Trace identities for unchanged Gaussian e^{-Q(D)}. Use the full noncommuting temporal holonomies.
DiE=mul(Di,EOM); DiJ=mul(Di,Jbig); DJ=(mul(As,Jbig)+mul(Jbig,A))%p
left=(inv4*tr(DiE)*tr(DiJ)-inv2*tr(mul(DiE,DiJ)))%p
right=(-inv2*tr(mul(Di,DJ))+inv2*tr(A)*tr(DiJ))%p
assert left==right and right!=0
print(tests,'actual 3D AP upper-bond/oblique-projector reductions;',nonzero_res,'nonzero inner remainders;')
print('six uncollapsed time slices; projected EOM has no +/-2 and trace zero;', 'overlap Wick/Berezin contact mod',p,'=',right)
