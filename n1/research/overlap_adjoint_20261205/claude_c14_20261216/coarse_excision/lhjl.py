# Check of Lemma HJL_loc: H^2 >= 1 - 3*W1, W1 = site multiplication by w1(x) = sum_{p contains x} ||1-R(U_p)||.
# Reports lam_min(H^2 - 1 + 3 W1) (proved >= 0), the sharpest c with H^2 - 1 + c W1 >= 0 (bisection),
# min eig H^2, 1 - 30 max omega (global HJL form), N(mu1) = #eig H^2 < 1/2 and the bound dof*#{x: 3 w1(x) > 1/2}.
import sys, os, numpy as np, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
t0=time.time()
d=int(sys.argv[1]); L=int(sys.argv[2]); rep=sys.argv[3]; seed=int(sys.argv[4]); kinds=sys.argv[5].split(',')
rng=np.random.default_rng(seed); V=L**d
def field(kind):
    nm,val=kind.split(':'); val=float(val)
    links=[]
    for i in range(V):
        row=[]
        for mu in range(d):
            if rep=='u1':
                a=rng.normal(0,val) if nm=='iid' else rng.normal(0,0.05)
                row.append(np.array([[np.exp(1j*a)]]))
            else:
                v=rng.normal(0,1,3)*(val if nm=='iid' else 0.05)/2
                row.append(adj(su2(v)).astype(complex))
        links.append(row)
    if nm=='kick':   # one link rotated by angle val on top of a smooth (0.05) background
        if rep=='u1': links[0][0]=links[0][0]*np.exp(1j*val)
        else: links[0][0]=adj(su2(np.array([0,0,val/2])))@links[0][0]
    return links
nc=1 if rep=='u1' else 3
for kind in kinds:
    links=field(kind)
    H,C,ns=kernel(links,L,d,nc); H2=H@H
    w1,om=omega_site(links,L,d,nc)
    W=np.kron(np.diag(np.repeat(w1,nc)),np.eye(ns))
    I=np.eye(H.shape[0])
    m3=np.linalg.eigvalsh(H2-I+3*W)[0]
    lo,hi=0.0,3.0
    if np.linalg.eigvalsh(H2-I)[0]>=0: hi=0.0
    else:
        for _ in range(40):
            c=(lo+hi)/2
            if np.linalg.eigvalsh(H2-I+c*W)[0]>=0: hi=c
            else: lo=c
    e=np.linalg.eigvalsh(H2)
    N=int(np.sum(e<0.5)); Nb=nc*ns*int(np.sum(3*w1>0.5))
    print('d=%d L=%d %s %-10s max_om=%.4f max_w1=%.4f | lam_min(H2-1+3W1)=%+.4e  c_min=%.4f | min eig H2=%.4f  1-30max_om=%+.3f | N(1/2)=%d  bound=%d'%(
        d,L,rep,kind,om.max(),w1.max(),m3,hi,e[0],1-30*om.max(),N,Nb),flush=True)
print('[t=%.1fs]'%(time.time()-t0))
