"""Exercise SU(3) frame gluing with nearly coincident complex rows."""
import numpy as np
from finite import rng, close, su3

def completion(z):
    u,s,v=np.linalg.svd(z,full_matrices=False)
    q=u@v
    return np.vstack([q,np.cross(*q).conj()]),s.min()

for t in (1.,.01,1.e-6):
    for _ in range(25):
        z=rng.normal(size=(2,3))+1j*rng.normal(size=(2,3))
        z[1]=z[0]+t*z[1]
        u=su3(1.)
        j,s=completion(z)
        close(j@j.conj().T,np.eye(3))
        close(np.linalg.det(j),1.)
        close(completion(z@u)[0],j@u,2.e-13/s)
        w=z+1.e-3*t*rng.normal(size=z.shape)
        assert np.linalg.norm(completion(w)[0]-j)<10*np.linalg.norm(w-z)/s
print('OK | 75 two-frame completions, complex cross product and right covariance')
