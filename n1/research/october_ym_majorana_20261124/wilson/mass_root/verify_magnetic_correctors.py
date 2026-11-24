"""Exact Landau-level quasimodes of the original forward/backward Wilson shifts."""
from fractions import Fraction as F
from math import factorial


GROUND={(0,0,0):F(1)}


def add(out,key,value):
    out[key]=out.get(key,0)+value
    if not out[key]: del out[key]


def combine(out,src,factor=1):
    for key,value in src.items(): add(out,key,factor*value)


def axis_derivative(state,plane,raising):
    # D_x=(2 partial-x)/2 and D_y/i=(2 partial+x)/2.
    out={}
    for key,v in state.items():
        p=list(key)
        if p[plane]:
            n=p[plane];p[plane]-=1;add(out,tuple(p),n*v);p[plane]+=1
        p[plane]+=1;add(out,tuple(p),raising*v/2)
    return out


def gamma(state,plane,raising):
    # gamma_x=c+c^dagger and gamma_y/i=c-c^dagger.
    out={}
    for (a,b,mask),v in state.items():
        lower=(mask&((1<<plane)-1)).bit_count()
        sign=(-1)**lower*(1 if mask&(1<<plane) else raising)
        add(out,(a,b,mask^(1<<plane)),sign*v)
    return out


def term(state,degree):
    out={}
    for plane in (0,1):
        for y in (False,True):
            src=state
            for _ in range(degree): src=axis_derivative(src,plane,1 if y else -1)
            if degree%2:
                src=gamma(src,plane,-1 if y else 1)
                scale=(-1)**((degree+1)//2) if y else 1
            else:
                scale=-((-1)**(degree//2) if y else 1)
            combine(out,src,F(scale,factorial(degree)))
    return out


def chirality(state):
    return {key: v*(-1)**(1+key[-1].bit_count()) for key,v in state.items()}


def inverse_h1(state):
    out=chirality(term(state,1))
    return {key:v/(2*(key[0]+key[1]+key[2].bit_count())) for key,v in out.items()}


def calculate(order):
    # u_j lies in the ground-state orthogonal complement for j>0.
    modes=[GROUND]
    masses={}
    for k in range(2,order+1):
        residual={}
        for l in range(2,k+1):
            combine(residual,term(modes[k-l],l))
            combine(residual,modes[k-l],-masses.get(l,0))
        masses[k]=residual.get((0,0,0),0)
        combine(residual,GROUND,-masses[k])
        correction=inverse_h1(chirality(residual))
        correction={key:-v for key,v in correction.items()}
        assert (0,0,0) not in correction
        combine(residual,term(correction,1))
        assert not residual
        modes.append(correction)
    return masses

if __name__=='__main__':
    masses=calculate(12)
    print('Mass coefficients by powers of B:',[masses[j] for j in range(2,13,2)])
    assert masses[2]==1 and masses[4]==-F(1,8)
    assert all(masses[r]==0 for r in range(3,13,2))
