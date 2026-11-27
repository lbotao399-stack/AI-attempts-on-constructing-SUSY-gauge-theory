"""Uniform complex disk and Cauchy zero-jet tail for fixed-U,V tag law."""
from fractions import Fraction as F
from math import log1p,tanh
DEGREE=8
PENALTY=2
B=F(1,4)
EPS=F(3,352)

def disk_coefficients(R=EPS,b=B):
    """Bound polymer deletion residual by geometric enumeration."""
    q=4*(2*DEGREE-2)*R/(1-b)
    if q>=1: raise ValueError('polymer geometric test diverges')
    return DEGREE*R/(1-b)/(1-q)

def cauchy_tail(beta,order=2,base=F(59157,79507)):
    # The conservative radius avoids deciding with float whether the
    # exact logarithmic radius exceeds a rounded approximation.
    radius=F(1,237)
    x=abs(F(beta))/radius
    if x>=1:raise ValueError('outside conservative complex disk')
    return base*(1+B)/(1-B)*x**(order+1)/(1-x)

def exact_check():
    assert disk_coefficients()==B
    # log(1+e) >= e-e^2/2 > 2/237, rationally verified.
    assert EPS-EPS**2/2 > F(2,237)
    dt=cauchy_tail('1/8000')
    assert dt<F(1,25000)
    j0=F(59157,79507)
    j1=F('530543335147550623161368/2343787760459876276195325')
    j2=F('-149048689218427115226047795639495122758340384/373099749164730411455099955329680477864726125')
    t=F(1,8000)
    approx=j0+t*j1+t*t*j2/2
    assert F(74404,100000)<approx-dt and approx+dt<F(74411,100000)
    return {'status' :'TAG_ONLY_FIXED_U_V_LOCAL_ANALYTIC', 'epsilon':str(EPS),
            'radius_rep_beta_exact':log1p(float(EPS))/2,
            'radius_used':str(F(1,237)),
            'certified_outward_interval':['0.74404','0.74411'], 'beta_test':'1/8000','order2_tail_bound':str(dt),'order2_tail_float':float(dt),
            'dobrushin_at_1/17':8*tanh(2/17)}

if __name__=='__main__':
    import json
    print(json.dumps(exact_check(),indent=2))
