"""Review-only selected Pfaffian cofactor columns. No rank guess changes output."""
import numpy as np
from scipy.linalg import solve

def parity(i):
    return (-1)**sum(x>y for k,x in enumerate(i) for y in i[k+1:])

def complete_pivots(M,leave=0):
    A=np.asarray(M,dtype=complex).copy(); N=len(A); ids=list(range(N))
    if N%2 or leave not in (0,2) or N<leave:
        raise ValueError('expected even skew dimensions')
    piv=[]
    for k in range(0,N-leave,2):
        B=np.triu(abs(A[k:,k:]),1)
        i,j=np.unravel_index(np.argmax(B),B.shape); i+=k; j+=k
        if A[i,j]==0: return ids,piv,0j
        for x,y in ((k,i),(k+1,j)):
            if x!=y:
                A[[x,y],:]=A[[y,x],:]
                A[:,[x,y]]=A[:,[y,x]]
                ids[x],ids[y]=ids[y],ids[x]
        p=A[k,k+1]; piv.append(p)
        a,b=A[k,k+2:].copy(),A[k+1,k+2:].copy()
        A[k+2:,k+2:] += (np.outer(b,a)-np.outer(a,b))/p
    return ids,piv,(A[-2,-1] if leave else 0j)

def pf(A):
    if len(A)==0: return 1+0j
    i,p,_=complete_pivots(A)
    if len(p)*2<len(A):return 0j
    return parity(i)*np.prod(p)

def rank2(M,ids):
    # By construction B is n-2 by 2, so this factor has only two RHS.
    T=M[np.ix_(ids,ids)]
    A=T[:-2,:-2].astype(complex); B=T[:-2,-2:].astype(complex)
    Xtop=-solve(A,B) if len(A) else B
    G=T[-2:,-2:]-np.einsum('ab,bc->ac',B.T,Xtop)  # D+B.T A^-1 B
    P=parity(ids)*pf(A)
    if not (np.isfinite(P) and abs(P)>0):raise np.linalg.LinAlgError('bad pivot chart')
    return ids,A,P,G[0,1],np.vstack([Xtop,np.eye(2)])

def selected(rr,cols,exact_rank2=False):
    ids,A,P,e,X=rr; N=len(ids)
    pos=np.argsort(ids)[cols]
    Ji=np.array([[0,-1],[1,0]])
    out=np.einsum('ab,bc,dc->ad',X,Ji,X[pos])
    if not exact_rank2 and e!=0:
        good=np.flatnonzero(pos<N-2)
        if len(good):
            rhs=np.zeros((len(A),len(good)),complex)
            rhs[pos[good],np.arange(len(good))]=1
            out[:-2,good]+=e*solve(A,rhs)
    return P*out[np.argsort(ids),:]

