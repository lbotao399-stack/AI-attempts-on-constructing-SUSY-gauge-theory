"""Extract rigorous midpoint q intervals from full FFT table, correcting signed Nyquist wraps."""
import numpy as np,itertools as it,os
p=os.environ.get('PKEY','1000');bits=np.array(list(map(int,p)));ls=np.array(list(it.product(range(-1,2),repeat=4)))
actual=bits+4*ls;signed=(actual+6)%12-6;k=actual%12
D=np.load('cert_q_scalar_fft_fine12_bounds_dec27.npz')['Q'];Q=D[tuple(k.T)].copy();ph=(-1.)**((actual-signed)//12)
sign=ph[:,:,None]*ph[:,None,:];Q=np.where(sign[...,None]>0,Q,-Q[...,::-1]);assert np.all(Q[...,0]<=Q[...,1])
np.savez('cert_q_fft_fine12_p'+p+'_bounds_dec27.npz',aliases=ls,Q=Q)
print(p,'max interval width',np.max(Q[...,1]-Q[...,0]))
