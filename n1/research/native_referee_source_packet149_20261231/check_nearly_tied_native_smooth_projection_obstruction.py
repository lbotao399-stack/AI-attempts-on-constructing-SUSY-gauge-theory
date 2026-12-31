#!/usr/bin/env python3
"""Exact rational scalar packet check: near tie makes grouped mask discontinuous."""
from fractions import Fraction as F

def main():
    tests=0
    for n in (2,3,5,10,20,100,1000):
      mu=F(1,n); eps=mu**2
      for q0 in (F(1,2),F(1,10)):
        k1=(1/mu/F(2),-1/mu/F(2))
        s=1+eps
        k2=(1/mu/(1+s*s),-s/mu/(1+s*s))
        r=(k1[0]+k2[0])/2; b=(k1[1]+k2[1])/2
        fi=r*r+b*b; prob=mu**2
        assert F(1,8)<=prob*fi<=1
        assert 0<prob*4*r<=2*mu
        sc=1+eps/2
        rc=1/mu/(1+sc*sc); bc=-sc/mu/(1+sc*sc)
        cell=abs(bc)/4
        assert prob*fi*cell>=F(1,64)/mu
        # Native half-overlap squared heights, rescaled by m^2=(q0*mu)^2.
        h1=1/(1+q0*q0*mu*mu)
        h2=s*s/(1+q0*q0*mu*mu*s*s)
        assert 0<h2-h1<=3*eps
        # Row B h has C projection (h1-h2)/2.  NormSq of K_C row
        # is rc^2+bc^2. Positive appended pair expectation with mass mu.
        app=prob*fi*mu*(h2-h1)**2/4*(rc*rc+bc*bc)
        assert app<=F(9,4)*eps**2/mu<=F(9,4)*mu**3
        # At exact tie E_low merges; B K_I vanishes on the symmetric bank.
        tests+=1
    print(f"PASS {tests}: exact near-tied native height split divergence and smooth polynomial projected pair suppression")
if __name__=='__main__': main()
