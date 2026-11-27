"""Exact native connector predictor-cut crossing on the one-defect fine fiber."""
from fractions import Fraction as F
from full_bond_marginal import groups
from two_tag_incident import apow

def a(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def run():
    labels=groups(1)
    w=sum(m for (k,flag),m in labels if k==1)
    assert 0<w<1 and {k for (k,flag),m in labels}=={0,1}
    norm2=lambda t:1-2*w*(1-w)*(1-a(t)[0])
    # cut is exactly 1 - sqrt(norm2(1/2)): compare squared norms only.
    t=F(1,2)
    # Arbitrarily shrinking perturbations retain the strict branch signs.
    for n in (10,100,10000):
        assert norm2(t-F(1,n))>norm2(t)>norm2(t+F(1,n))
    x,y=a(t)
    mx,my=1-w+w*x,w*y
    n2=mx*mx+my*my
    assert n2==norm2(t)
    dot_i=mx
    dot_a=mx*x+my*y
    assert 0<dot_i and dot_i*dot_i<n2
    assert 0<dot_a and dot_a*dot_a<n2
    return {'native_prediction_A_mass':str(w),'cut_norm2':str(n2),
            'terminal_prediction_dot_numerators':[str(dot_i),str(dot_a)],
            'sides':'t<1/2 best, t=1/2 fallback equality, t>1/2 fallback',
            'scope':'fixed site tag, actual bond tag marginal; no full Calendar'}
if __name__=='__main__':print(run())
