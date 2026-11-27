"""Exact inequalities for same-tag-likelihood fixed-terminal reweighting."""
from fractions import Fraction as F
from signed_two_field_conditioning import check

def exponent(t):
    # relative reweighting R(U1)/R(U0) = 2^this rational after
    # V on 27 seam links is shifted to ((1-t²)/(1+t²),2t/(1+t²)).
    t=F(t)
    c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
    assert c*c+s*s==1
    delta=F(-2,5)*(c-1)+F(4,5)*s
    return 27*5*delta

def run():
    src=check()
    assert src['altered']==27 and src['p_minus']=='3/7'
    good=exponent('1/1000')
    bad=exponent('1/100')
    # Without numerically rounding 2^r: 2^good < 2^(1/4) < 5/4.
    assert 0<good<F(1,4) and 2<F(5,4)**4
    theta=(F(5,4)-1)/(F(5,4)+1)
    assert theta==F(1,9)<F(1,7)
    assert 1-F(3,4)*F(5,4)==F(1,16)
    assert (1+F(15,16))/(1-F(15,16))==31
    # Bad scenario is a true sign flip, not only failure of sufficient bound.
    assert bad>2 and 1-F(3,4)*4==-2
    return {'small_perturbation_exponent':str(good),'large_perturbation_exponent':str(bad),
            'good_denominator_lower_bound':'1/16','good_uniform_error_amplification_upper':'31',
            'bad_denominator_upper_bound':'-2',
            'scope':'BOUND EXACT FOR SIGNED SYNTHETIC FINE MASSES; NOT ORIGINAL PF SIGN'}
if __name__=='__main__':print(run())
