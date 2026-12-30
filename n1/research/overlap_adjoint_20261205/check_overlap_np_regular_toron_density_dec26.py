#!/usr/bin/env python3
"""Actual flat AP overlap spectrum and regular toron one-loop Hessian density.
Only regular flat Gaussian determinant factors, NOT the full finite integral.
The logarithmic enhanced-point theorem is proved separately by tree gauge.
"""
import numpy as np,itertools

def logweights(shape,r,direction):
    dims=np.array(shape,dtype=float); sites=np.array(list(itertools.product(*(range(s) for s in shape))),float)
    periodic=(2*np.pi*sites)/dims; ap=periodic+np.pi/dims
    h=r*np.asarray(direction,dtype=float)
    # gauge charged color roots; neutral factor independent of h and harmonic removed
    gauge=0.
    ferm=0.
    for charge in (-1,0,1):
        if charge:
            k=periodic+2*charge*h/dims
            delta=4*np.sum(np.sin(k/2)**2,axis=1)
            assert np.min(delta)>0
            # four-dimensional covariantly transverse Gaussian and FP product
            gauge-=np.sum(np.log(delta))
        p=ap+2*charge*h/dims
        W=np.sum(1-np.cos(p),axis=1)-1
        omega=np.sqrt(W*W+np.sum(np.sin(p)**2,axis=1))
        A=(1+W/omega)/2
        assert np.min(A)>0
        # spin multiplicity 4 and Majorana Pf=det(A)^1/4
        ferm+=np.sum(np.log(A))
    return float(gauge),float(ferm)

if __name__=='__main__':
    direction=np.array([1.,2.,-1.5,.7]);direction/=np.linalg.norm(direction)
    for shape in [(4,4,4,4),(4,4,4,6)]:
        prev=None; vals=[]
        print('shape',shape,'r','slope d log density/d log r','log density +4log r','fermion logPf')
        for r in [0.4,0.2,0.1,0.05,0.025,0.0125,0.00625,0.003125]:
            g,f=logweights(shape,r,direction);w=g+f
            slope=float('nan') if prev is None else (w-prev[1])/np.log(r/prev[0])
            print(' '.join(f'{x:.10g}'for x in [r,slope,w+4*np.log(r),f]))
            vals.append(w+4*np.log(r));prev=(r,w)
        assert abs(slope+4)<.001
        assert abs(vals[-1]-vals[-2])<.001
    print('PASS regular flat determinant density r^-4 and finite AP Pf at central limit')
