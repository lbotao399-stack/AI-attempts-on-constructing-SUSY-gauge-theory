from fractions import Fraction as F

def signed_minus_log_half(d):
    z,a,b=d
    if z==0:raise ValueError('undefined')
    return (a*a-z*b)/(2*z*z)

def check():
    # Previous actual endpoint-tag example, V=I ends with Q=A and Q=I.
    # Signed masses are arithmetic controls, not an observed physical measure.
    probes=[(F(3,5),2),(F(1),-1)]
    p=2
    z=sum(w for _,w in probes)
    beta1=sum(w*p*r for r,w in probes)
    beta2=sum(w*p*p*(r*r-F(1,4)) for r,w in probes)
    coarse=(z,F(0),F(0))  # any coarse direction, native kernel K(0)=1
    assert signed_minus_log_half(coarse)==0
    assert signed_minus_log_half((z,beta1,beta2))==F(57,50)
    # Original scalar source at a fixed row changes its raw weight without
    # changing U/V; the coarse-angle tape does not read that arbitrary mark.
    source=(z,F(4),F(8))  # first atom bears h=2; second bears h=0.
    assert signed_minus_log_half(source)==4
    return {'coarse_angle_at_beta_zero':str(signed_minus_log_half(coarse)),
            'incoming_Rep_beta':str(signed_minus_log_half((z,beta1,beta2))),
            'independent_scalar_source':str(signed_minus_log_half(source))}
if __name__=='__main__':print(check())
