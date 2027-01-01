"""Independent finite check of exact bare Wilson Hdelta formula, with literal centered aliases."""
import itertools, numpy as np
def q(p): return np.exp(1j*p)-1
def delta(p): return np.vdot(q(p),q(p)).real
faces=list(itertools.combinations(range(4),2))
def d1(p):
    v=q(p); out=np.zeros((6,4),complex)
    for n,(i,j) in enumerate(faces):
        out[n,j]=v[i];out[n,i]=-v[j]
    return out
def line(L,k):return np.exp(1j*np.arange(L)[:,None]*k[None,:]).sum(0)
def box(L,k):return np.prod(np.exp(1j*(np.arange(L)-(L-1)/2)[:,None]*k[None,:]).mean(0))
def check(L,J,kappa,p):
    k=p/L; e=line(L,k); B=box(L,k)**J
    a=np.abs(B*e)**2/L**2
    s=L**2*delta(k)
    R=np.full(4,1/kappa)
    for ell in itertools.product(range(-(L//2),L//2+1),repeat=4):
        if not any(ell): continue
        t=(p+2*np.pi*np.array(ell))/L
        R=R+np.abs(box(L,t)**J*line(L,t))**2/(L**4*delta(t))
    G=a+s*R
    h=1/abs(B)**2-np.sum(abs(q(p))**2*R/(a*G))
    H=np.array([1/(h*G[i]*G[j]) for i,j in faces])
    fac=np.array([(R[i]*G[j]+a[i]*R[j])/(G[i]*G[j]) for i,j in faces])
    correct=fac
    stale=H*fac
    F2=np.array([B*e[i]*e[j] for i,j in faces])
    Y0=abs(B)**2*h
    D=d1(p); Dl=d1(k); Dstar=D.conj().T
    first=np.diag((Y0/L**4)*F2.conj())
    def sym(hd):
        return first+(np.diag(hd/F2)@D@np.diag(G)-np.diag(1/F2)@D@np.diag(R))@Dstar
    # true curvature transfer equation (8.21)
    target=np.diag((B*e).conj())@Dstar/L**4
    eps=np.max(np.abs(Dl.conj().T@sym(correct)-target))
    bad=np.max(np.abs(Dl.conj().T@sym(stale)-target))
    ratio=np.max(np.abs(s*correct-(1-(Y0/L**4)*abs(F2)**2*H)))
    print(f'L={L} J={J} kappa={kappa}: H01={H[0]:.9g}, corrected {eps:.3g}, stale {bad:.9g}, metric {ratio:.3g}')
    assert eps<1e-10 and ratio<1e-10
    assert bad>1e-5
for L,J,kappa,p in [(5,4,.1,[np.pi/2,0,0,0]),(3,4,.2,[.9,.4,.2,.1]),(5,5,.3,[.3,.8,-.5,.2])]:
    check(L,J,kappa,np.array(p))

def bare(p):
    return delta(p),1.+0j,np.ones(4),np.zeros(4)
def hard2(p):
    k=p/2; s=4*delta(k);a=abs(line(2,k))**2/4; R=np.zeros(4)
    for ell in itertools.product([0,1],repeat=4):
        if not any(ell):continue
        t=(p+2*np.pi*np.array(ell))/2
        R+=abs(line(2,t))**2/(16*delta(t))
    return s,1.+0j,a,R
def props(S,p):
    s,b,a,r=S(p);g=a+s*r
    h=1/abs(b)**2-np.sum(abs(q(p))**2*r/(a*g))
    H=np.array([1/(h*g[i]*g[j]) for i,j in faces])
    return s,b,g,h,H

def generic(S,L,J,kappa,p):
    k=p/L; e=line(L,k);B=box(L,k)**J
    sk,b,g,h,Hin=props(S,k)
    a=np.abs(B*e)**2*g/L**2
    s=L**2*sk
    R=np.full(4,1/kappa)
    for ell in itertools.product(range(-(L//2),L//2+1),repeat=4):
        if not any(ell):continue
        t=(p+2*np.pi*np.array(ell))/L
        sl,_,gl,_,_=props(S,t)
        R=R+abs(box(L,t)**J*line(L,t))**2*gl/(L**4*sl)
    G=a+s*R
    ho=np.sum(abs(q(p))**2/G)/s
    H=np.array([1/(ho*G[i]*G[j]) for i,j in faces])
    fac=np.array([(R[i]*G[j]+a[i]*R[j])/(G[i]*G[j]) for i,j in faces])
    correct=Hin*fac; stale=H*fac
    F2=np.array([B*e[i]*e[j] for i,j in faces])
    Y0=abs(B)**2*ho/h
    D=d1(p); Dl=d1(k); Dstar=D.conj().T
    first=np.diag(Y0*F2.conj()/L**4)
    def sym(hd):
        return first+(np.diag(hd/F2)@D@np.diag(G)-np.diag(Hin/F2)@D@np.diag(R))@Dstar
    target=np.diag((B*e).conj())@Dstar/L**4
    eps=np.max(np.abs(Dl.conj().T@sym(correct)-target))
    bad=np.max(np.abs(Dl.conj().T@sym(stale)-target))
    ratio=np.max(np.abs(s*correct-(Hin-(Y0/L**4)*abs(F2)**2*H)))
    print(f'{S.__name__} L={L}: Hin01={Hin[0]:.9g}, Hout01={H[0]:.9g}; corrected {eps:.3g}, stale {bad:.9g}, ratio {ratio:.3g}')
    assert eps<1e-10 and ratio<1e-10 and bad>1e-5
for args in [(hard2,5,4,.1,[np.pi/2,0,0,0]),(hard2,3,4,.2,[.9,.4,.2,.1]),(hard2,5,5,.3,[.3,.8,-.5,.2])]:
    generic(*args[:-1],np.array(args[-1]))
