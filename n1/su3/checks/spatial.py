"""Free reflected crosses with the finite time seam and spatial AP momenta."""
from itertools import product
import numpy as np
from finite import gamma, close

def gram(k,T,m):
    B=np.sum(1-np.cos(k))
    v=np.sin(k)
    data=[]
    for p in np.pi*(1+2*np.arange(T))/T:
        x=np.cos(p)
        w=np.sqrt(1+B*B+v@v-2*B*x)
        a=(1+m)/2
        b=(1-m)/2
        sl=sum(z*g for z,g in zip([*v,np.sin(p)],gamma))
        inv=np.linalg.inv(a*np.eye(4)+b*((B-x)*np.eye(4)+1j*sl)/w)
        data.append((p,-gamma[3]@inv))
    K=np.block([[sum(np.exp(-1j*(t+s+1)*p)*u for p,u in data)/T
                  for t in range(T//2)] for s in range(T//2)])
    close(K,K.conj().T)
    assert np.linalg.eigvalsh(K).min()>-1.e-10
count=0
for L,T in [(2,2),(4,8),(6,12)]:
    for k in product((np.arange(L)*2+1)*np.pi/L,repeat=3):
        for m in [0.,.03,.79,1.]:
            gram(k,T,m)
            count+=1
print('OK |',count,'free AP momentum and mass reflected matrices, near and far images')
