"""Compare exact closed temporal kernels with the original two-frequency clover traces."""
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path

import numpy as np

ward = run_path(str(Path(__file__).with_name('ward_matrix.py')))
matrix, mult = ward['matrix'], ward['mult']


def time_matrix(n,t,m):
    out=np.zeros((2,3))
    for mode in combinations_with_replacement(range(n//2+1),3):
        q=2*np.pi*np.array(mode)/n
        a=1-np.cos(q)
        w=a.sum()
        u=1+m+w
        delta=(2*m*(1+w)+m*m+w*w+a@a)/(2*u)
        # Stable at m=q=0 and at very small nonzero mass.
        ef=2*np.arcsinh(np.sqrt(((m+w)**2+np.sin(q)@np.sin(q))/(4*u)))
        eg=2*np.arcsinh(np.sqrt(w/2))
        if ef:
            f=(np.exp(-t*ef)*(-np.expm1(-(n-2*t)*ef)) /
               (2*u*np.sinh(ef)*(1+np.exp(-n*ef))))
        else: f=(n-2*t)/(4*u)
        df=-(np.exp(-t*ef)+np.exp(-(n-t)*ef))/(2*u*(1+np.exp(-n*ef)))
        if not any(mode):
            ag=1/n
            dag=ddag=0.
        else:
            h=4*np.sin(q/2)**2
            c=np.cos(q/2)**2
            geom=sum((h[i]+h[j])*c[i]*c[j] for i,j in ((0,1),(0,2),(1,2)))
            ag=geom*(np.exp(-t*eg)+np.exp(-(n-t)*eg))/(2*np.sinh(eg)*(-np.expm1(-n*eg)))
            dag=-geom*np.exp(-t*eg)*(-np.expm1(-(n-2*t)*eg))/(2*(-np.expm1(-n*eg)))
            ddag=np.sinh(eg)**2*ag
        htime=-ag*df-dag*f
        smass=ag*f*(m-delta)*(np.cosh(ef)+np.cosh(eg))
        src=np.array([[smass,-ddag*f-dag*df,ag*f*delta], [delta*htime,0.,htime]])
        out+=src*(mult(mode,n)/n**3)
    return out


if __name__=='__main__':
    for n,t in [(5,2),(8,3),(12,3),(32,15)]:
        for m in [-1/2592,0.,1/2592]:
            closed=time_matrix(n,t,m)
            direct=matrix(n,t,m)
            np.testing.assert_allclose(closed,direct,rtol=5e-10,atol=4e-17)
            assert closed[0,1]<0<closed[1,2]
    print('All six entries agree for each of 12 finite-torus and mass choices.')
