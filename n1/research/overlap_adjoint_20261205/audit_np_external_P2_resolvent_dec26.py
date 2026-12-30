import sys,runpy,numpy as np
script='check_overlap_np_external_P2_resolvent_dec26.py'
sys.argv=[script,'--quad','128','--check']
d=runpy.run_path(script)
shape=d['shape'];sites=d['sites'];ix=d['ix'];V=int(d['V']);G=d['G'];ch=d['ch'];E=np.eye(4);nb=d['nb'];rng=np.random.default_rng(1261)
def dense(A=None,odd=None):
    out=np.eye(4*V,dtype=complex)*3 if A is None else np.zeros((4*V,4*V),complex)
    if A is None:out=np.kron(np.eye(V),3*ch).astype(complex)
    for x in sites:
        for m in range(4):
            y=nb(x,m);s=-1 if x[m]==shape[m]-1 else 1
            u=1 if A is None else A[x+(m,)]
            i=slice(4*ix[x],4*ix[x]+4);j=slice(4*ix[y],4*ix[y]+4)
            out[i,j]+=s*u*(ch@(G[m]-E))/2
            out[j,i]+=s*u*(ch@(-G[m]-E))/2*(-1 if odd else 1)
    return out
H=dense();ev,U=np.linalg.eigh(H);ss=np.sign(ev);gap=ev[:,None]-ev[None,:];opp=ss[:,None]!=ss[None,:]
def div(B):
    out=np.zeros_like(B);out[opp]=(ss[:,None]-ss[None,:])[opp]*B[opp]/gap[opp];return out
v=rng.normal(size=shape+(4,));u=rng.normal(size=shape+(4,));X=rng.normal(size=shape+(4,4))+1j*rng.normal(size=shape+(4,4))
A=dense(u,True);B=dense(v,True);C=dense(u*v/2,False);ae=U.conj().T@A@U;be=U.conj().T@B@U;ce=U.conj().T@C@U;sa=div(ae);sb=div(be)
s2=np.zeros_like(ce);ds=ss[:,None]-ss[None,:];s2[opp]=(ds*ce+sb@ae-be@sa)[opp]/gap[opp];s2[~opp]=-(sb@sa)[~opp]/(ss[:,None]+ss[None,:])[~opp]
flat=X.reshape(4*V,4)
def rel(A,B):return float(np.linalg.norm(A-B)/max(np.linalg.norm(B),1e-30))
checks={'H_AP':rel(d['fftop'](d['h'],X).reshape(4*V,4),H@flat),'H1':rel(d['Hfield'](u,X).reshape(4*V,4),A@flat),'H2':rel(d['Hfield'](u*v/2,X,False).reshape(4*V,4),C@flat),'S1':rel(d['S1'](u,X).reshape(4*V,4),U@sa@U.conj().T@flat),'S2_ordered':rel(d['S2'](u,v,X).reshape(4*V,4),U@s2@U.conj().T@flat)}
# Color contraction: F at x paired with u (a) and F at y paired with v (b).
eps=np.zeros((3,3,3),int)
from itertools import permutations
for i,j,k in permutations(range(3)):eps[i,j,k]=(-1)**((i>j)+(i>k)+(j>k))
color=(sum((eps[:,:,b]@eps[:,:,a])[a,b] for a in range(3) for b in range(3)),sum((eps[:,:,a]@eps[:,:,b])[a,b] for a in range(3) for b in range(3)))
print('independent random dense error',checks,'ordered reverse color',color)
assert max(checks.values())<1e-12 and color==(6,0)
