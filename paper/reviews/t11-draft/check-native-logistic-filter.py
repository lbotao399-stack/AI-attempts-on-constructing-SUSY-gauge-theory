"""Independent finite numerical source identity test, not a proof/field fit.
Compare all Grassmann source coefficients of paired heat filter and D_t.
"""
import numpy as np
from itertools import combinations
from functools import lru_cache

def pf(A):
    n=len(A)
    if n==0: return 1.+0j
    if n%2: return 0.+0j
    return sum((-1)**(j+1)*A[0,j]*pf(np.delete(np.delete(A,[0,j],axis=0),[0,j],axis=1)) for j in range(1,n))

def bits(m,n): return [i for i in range(n) if (m>>i)&1]
def wedge_sign(u,v):
    return (-1)**sum(1 for i in u for j in v if i>j)

def create(n,j):
    A=np.zeros((1<<n,1<<n),complex)
    for x in range(1<<n):
        if not ((x>>j)&1): A[x|(1<<j),x]=(-1)**((x&((1<<j)-1)).bit_count())
    return A

def poly_mul(A,B,n):
    C=np.zeros(1<<n,complex)
    for u in range(1<<n):
        if A[u]==0: continue
        for v in range(1<<n):
            if (u&v)==0 and B[v]!=0:
                C[u|v]+=A[u]*B[v]*wedge_sign(bits(u,n),bits(v,n))
    return C

def gauss_poly(A):
    n=len(A); out=np.zeros(1<<n,complex)
    for mask in range(1<<n):
        I=bits(mask,n)
        if len(I)%2==0: out[mask]=pf(A[np.ix_(I,I)])
    return out

def test(n,t,rng):
    J=np.kron(np.eye(n//2),np.array([[0,1],[-1,0]],complex))
    G=np.diag([1]*(n//2)+[-1]*(n//2))
    C=-J@G
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    X=(X+X.conj().T)/2
    A=(X+J@X.conj()@np.linalg.inv(J))/2
    ev,Q=np.linalg.eigh(A)
    A=A/(max(abs(ev))+1e-15)*1.5
    ev,Q=np.linalg.eigh(A)
    E=(Q*np.exp(2*t*ev))@Q.conj().T
    tanh=(Q*np.tanh(t*ev))@Q.conj().T
    D=(np.eye(n)+G@tanh)/2
    Ct=E@J
    assert np.linalg.norm(Ct+Ct.T)<1e-8
    assert np.linalg.norm(C@D+(C@D).T)<1e-8
    wave=gauss_poly(Ct)
    create_ops=[create(n,i) for i in range(n)]
    ops=[]
    for i in range(n):
        if i<n//2: ops.append(sum(J[i,j]*create_ops[j] for j in range(n)))
        else: ops.append(create_ops[i].T)
    P=np.zeros(1<<n,complex); bra=(1<<(n//2))-1
    for m in range(1<<n):
        v=wave.copy()
        for i in reversed(bits(m,n)): v=ops[i]@v
        P[m]=v[bra]
    raw=poly_mul(gauss_poly(np.linalg.inv(C)),P,n)
    factor=np.exp(0.5*np.logaddexp(0,2*t*ev).sum())
    rhs=np.zeros_like(raw)
    for m in range(1<<n):
        I=bits(m,n); K=[i for i in range(n) if not ((m>>i)&1)]
        if len(I)%2==0:
            rhs[m]=factor*(-1)**(len(I)*(len(I)-1)//2)*wedge_sign(K,I)*pf((C@D)[np.ix_(K,K)])/pf(C)
    err=np.max(abs(raw-rhs))/(1+np.max(abs(rhs)))
    assert err<1e-9,(n,t,err,raw[0],rhs[0])
    return err,len(raw)

if __name__=='__main__':
    rng=np.random.default_rng(20261230)
    count=0; mx=0
    for n,trials in [(4,30),(8,8)]:
        for i in range(trials):
            t=float([0,.1,.7,1.4][i%4])
            err,k=test(n,t,rng);count+=k;mx=max(mx,err)
    print(f'PASS {count} full-source coefficients; max relative scaled error={mx:.3g}')
