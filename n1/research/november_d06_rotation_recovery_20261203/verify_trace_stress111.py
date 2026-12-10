"""Exact trace stress algebra using the independently defined full native AP fixture."""
from pathlib import Path
import runpy
import numpy as np
ns=runpy.run_path(str(Path(__file__).with_name("verify_stress_contact_thermal111.py")))
globals().update({k:v for k,v in ns.items() if not k.startswith("__")})
I=real(np.eye(n,dtype=int));m=-pow(7,-1,P)%P
A=[];W=[];Ns=nabla;R=I*0;D=(m*I)%P;Ltot=I*0
def anti(a,b):return (cmul(a,b)+cmul(b,a))%P
def comm(a,b):return (cmul(a,b)-cmul(b,a))%P
for mu in range(4):
    w=(I-(S[mu]+adj(S[mu]))*half)%P;W.append(w)
    gamma=ckron(real(np.eye(len(sites),dtype=int)),ckron(ga[mu],real(np.eye(3,dtype=int))))
    aa=sum(dplus[X,mu]-dminus[X,mu] for X in sites)%P
    assert equal(aa,-Ns[mu]+cmul(gamma,(I-w)%P))
    assert equal(cmul(w,Ns[mu]),cmul(Ns[mu],w))
    A.append(aa);D=(D+w+cmul(gamma,Ns[mu]))%P
    R=(R+w-cmul(w,w)-cmul(cmul(gamma,w),Ns[mu]))%P
    Ltot=(Ltot+half*anti(aa,Ns[mu]))%P
assert equal(Ltot,D-m*I+R)
cnt=0;sumrx=I*0
for X in sites:
    pp=I*0;pp[:,sl(X),sl(X)]=I[:,sl(X),sl(X)]
    Lx=I*0;com=I*0
    for mu in range(4):
        Xm=step(X,mu,-1)
        aa=(dplus[X,mu]-dminus[X,mu]+dplus[Xm,mu]-dminus[Xm,mu])*half%P
        assert equal(aa,half*anti(pp,A[mu]))
        Lx=(Lx+half*anti(aa,Ns[mu]))%P
        com=(com+comm(A[mu],comm(pp,Ns[mu]))*half*half)%P
    Rx=(half*anti(pp,R)+com)%P;sumrx=(sumrx+Rx)%P
    assert equal(Lx,half*anti(pp,D)-m*pp+Rx)
    assert equal(cmul(tr(Rx),C),cmul(C,Rx))
    assert equal(adj(Rx),cmul(cmul(G5,Rx),G5))
    cnt+=1
assert equal(sumrx,R)
# Exact pure gauge trace second difference for arbitrary traceless site data.
g=np.array([[i+1,2*i-3,5*i+1,-8*i+1] for i in range(len(sites))])%P
assert np.all(g.sum(axis=1)%P==0)
for X in sites:
    actual=sum((2*g[idx[X],mu]+g[idx[step(X,mu,1)],mu]+g[idx[step(X,mu,-1)],mu])*half*half for mu in range(4))%P
    lap=sum((g[idx[step(X,mu,1)],mu]+g[idx[step(X,mu,-1)],mu]-2*g[idx[X],mu])*half*half for mu in range(4))%P
    assert actual==lap
print(f'PASS: actual uniform Wilson trace and {cnt} site-centered trace identities, compatible residual and sum; pure gauge trace second differences.')
