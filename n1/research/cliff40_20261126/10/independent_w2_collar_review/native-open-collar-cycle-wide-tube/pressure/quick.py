import numpy as np
from scipy.special import roots_chebyu
from math import log
x,wr=roots_chebyu(120); wh=2/np.pi*wr
U=np.array([np.sin((l+1)*np.arccos(x))/np.sqrt(1-x*x) for l in range(25)])
p0=4.76655131002
for s in [1.0,1.0625,1.125,1.1875,1.25,1.3125,1.375]:
 w=np.exp(13/9*(8*x-s*(4*x*x-1)))
 Z=np.sum(w*wh)
 a=np.einsum("ij,j->i",U,w*wh)/Z/np.arange(1,26)
 M=np.einsum("ij,kj,j->ik",U,U,w*wh/Z)
 R=np.max(np.linalg.eigvalsh(np.abs(a[:,None]*a[None,:])**1.5*M))
 tr=np.sum(np.arange(1,26)**2*np.abs(a)**3)
 p=(9*log(Z)+2*(17*log(R)+log(tr))/18)/13
 print(s, min(a), p,(p0-p)/s)
