"""Integer plaquette witnesses for strict Wilson accretivity at a fixed field."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import numpy as np
from wilson_gauge import geometry


def multiply(x, y):
    w, a, b, c = x.T
    v, d, e, f = y.T
    return np.stack((w*v-a*d-b*e-c*f, w*d+a*v+b*f-c*e,
                     w*e+b*v+c*d-a*f, w*f+c*v+a*e-b*d), axis=1)


def positive(matrix):
    a,b,c = matrix[0]
    _,d,e = matrix[1]
    _,_,f = matrix[2]
    return a>0 and a*d>b*b and a*d*f+2*b*c*e>a*e*e+d*c*c+f*b*b


def curvature_bound(p, side):
    _, forward, backward = geometry(side)
    v = side**4
    q = np.asarray(p, dtype=object)
    conjugate = np.array([1,-1,-1,-1], dtype=object)
    target = 1 << 24
    eye = np.eye(3,dtype=int).astype(object)
    lower = np.zeros((v,3,3),dtype=object)
    action_units = 0
    for mu,nu in combinations(range(4),2):
        for sm,sn in product((1,-1), repeat=2):
            endpoint = np.arange(v)
            loop = np.zeros((v,4),dtype=object)
            loop[:,0] = 1
            for axis,sgn in ((mu,sm),(nu,sn),(mu,-sm),(nu,-sn)):
                if sgn==1:
                    link = q[endpoint,axis]
                    endpoint = forward[endpoint,axis]
                else:
                    endpoint = backward[endpoint,axis]
                    link = q[endpoint,axis]*conjugate
                loop = multiply(loop,link)
            assert np.array_equal(endpoint,np.arange(v))
            sq = np.sum(loop*loop,axis=1)
            angular = loop[:,1:]
            outer = angular[:,:,None]*angular[:,None,:]
            num = 4*((sq-loop[:,0]**2)[:,None,None]*eye[None,:,:]-outer)
            # Entrywise downward error is less than one unit. Its symmetric
            # three-by-three operator norm is bounded by three grid units.
            lower += num*target//sq[:,None,None] - 3*eye
            if (sm,sn)==(1,1):
                for w,den in zip(loop[:,0],sq):
                    root = isqrt(den)
                    bound = root + int(w>=0 and root*root!=den)
                    action_units += target-w*target//bound
    # Test strict positive definiteness via integer leading principal minors.
    lo,hi=0,96*target+1
    if not all(positive(a) for a in lower):
        raise ArithmeticError('Curvature test did not certify a positive lower bound')
    while hi-lo>1:
        mid=(lo+hi)//2
        if all(positive(a-mid*eye) for a in lower):lo=mid
        else:hi=mid
    return dict(curvature_lower=str(Fraction(lo,target)), wilson_accretivity_lower=str(Fraction(lo,192*target)),
                wilson_action_upper=str(Fraction(action_units,target)))
