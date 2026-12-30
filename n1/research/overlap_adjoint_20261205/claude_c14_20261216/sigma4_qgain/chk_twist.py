# check T_i^* D(U) T_i = D(U^(i)),  U^(i)_mu(x) = conj(U_i(x-i)) U_mu(x-i) U_i(x-i+mu); chord |1-U^(i)_b/U_b| = plaquette chord
import numpy as np, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rzlib import overlap, seam, plaq, idx
n=8; rng=np.random.default_rng(3)
U=[np.exp(1j*rng.normal(0,0.6,(n,n))) for _ in (0,1)]; Us=seam(U,n)
D,_,_,_=overlap(Us,n)
def Tmat(Ul,i):
    T=np.zeros((2*n*n,2*n*n),complex)
    for x0 in range(n):
        for x1 in range(n):
            y=[x0,x1]; y[i]+=1; a=idx(x0,x1,n); b=idx(y[0],y[1],n)
            T[2*a:2*a+2,2*b:2*b+2]=Ul[i][x0,x1]*np.eye(2)
    return T
res=[]; chord=[]
for i in (0,1):
    Ui=[conj_ for conj_ in [None,None]]
    for mu in (0,1):
        Ui[mu]=np.conj(np.roll(Us[i],1,i))*np.roll(Us[mu],1,i)*np.roll(np.roll(Us[i],1,i),-1,mu)
    Di,_,_,_=overlap(Ui,n); T=Tmat(Us,i)
    res.append(np.abs(T.conj().T@D@T-Di).max())
    other=1-i; r=np.abs(1-Ui[other]/Us[other]); cp=np.abs(1-plaq(Us))
    chord.append(np.abs(r-np.roll(cp,1,i)).max()); chord.append(np.abs(1-Ui[i]/Us[i]).max())
print("max|T_i^* D T_i - D(U^(i))| =",max(res)," chord identity residual =",max(chord))
