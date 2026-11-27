from pathlib import Path
from hashlib import sha256
from itertools import product
from decimal import Decimal as D
import numpy as np
import sys,re
p=Path(sys.argv[1])
assert sha256((p/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(p))
from ward_sample import GAMMA as G
C=-np.kron(np.eye(12),np.kron(np.einsum('ij,jk->ik',G[0],G[2],optimize=False),np.eye(3)))
def split(A):
 B=np.einsum('ij,jk->ik',A,C,optimize=False)
 return (B-B.T)/2,(B+B.T)/2
def upper(X):
 S,R=split(X)
 U,d,Vh=np.linalg.svd(S,full_matrices=False)
 mm=lambda a,b:np.einsum('ij,jk->ik',a,b,optimize=False)
 residual=np.linalg.norm(S-mm(U*d,Vh))
 u=np.sqrt(1+np.linalg.norm(mm(U.conj().T,U)-np.eye(len(d)))+1e-9)
 v=np.sqrt(1+np.linalg.norm(mm(Vh,Vh.conj().T)-np.eye(len(d)))+1e-9)
 assert residual<=1e-10*np.linalg.norm(S)
 # Recomposition and Gram guards computed in warning-strict double; 1e-9 relative
 # pad is above 144-dimensional dot errors (including Frobenius).
 nuclear=float(u*v*d.sum()+12*residual+1e-9*np.linalg.norm(S))
 return min(nuclear,float(12*np.linalg.norm(S)*1.000000001)),float(np.linalg.norm(R))
for s in (1,2):
 d=np.load(f'e07_nine_shared_{s}.npz'); q=Path(f'e07_nine_shared_{s}.txt').read_text()
 m=re.search(r'new true W,J, pair moment and composition .*\] ([^\n]+)',q).group(1).split()
 merr,scale,scale_rad=map(D,m[4:7])
 n0,z0,old_nr,old_dr,_,_=map(lambda x:D(str(x)),d['totals'])
 kN,sN=upper(d['KN']);kD,sD=upper(d['KD'])
 pf,src,mix,round_src=map(lambda x:D(str(x)),d['terms'])
 assert old_nr>=pf+src+mix+round_src-D('1e-23')
 pg=old_nr-pf-src-mix-round_src
 # Original scalar parity rank≤24 halves Pf-only and mixed terms; source resolvent unchanged.
 nR=pf/2+src+mix/2+round_src+max(D(0),pg)+D('1.73e-14')+merr*(D(str(kN))+D('2.2e-13'))
 dR=old_dr+D('1.26e-9')+merr*(D(str(kD))+D('1.1e-8'))
 assert z0>dR
 vals=[(n0+a*nR)/(z0+b*dR) for a,b in product((-1,1),repeat=2)]
 print('case',s,'n0',n0,'z0',z0,'quad parts',pf,src,mix,'raw ports',round_src,max(D(0),pg),'K skew bound, rejected symF',kN,sN,kD,sD,'linear bound',merr*(D(str(kN))+D('2.2e-13')),'final nR,dR',nR,dR,'interval',min(vals),max(vals),'physical Z', (z0-dR)*(scale-scale_rad),(z0+dR)*(scale+scale_rad))
