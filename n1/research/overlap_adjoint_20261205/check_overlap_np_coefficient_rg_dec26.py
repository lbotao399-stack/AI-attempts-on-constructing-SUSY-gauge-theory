#!/usr/bin/env python3
"""Exact finite algebra checks of the coefficient RG/MOM memo; not a gauge integral."""
from fractions import Fraction as F
from itertools import product

def derivative_ratio():
    # A finite polynomial measure with some vanishing empty Pfaffians but
    # nonzero saturated observables. Independent differentiated numerator formula.
    z=F(2,3); energy=(0,1,2,3,4); empty=(2,0,3,0,1)
    weights=[z**e for e in energy]; P=[F(e) for e in energy]
    Z=sum(w*p for w,p in zip(weights,empty))
    Zp=sum(e*w*p for e,w,p in zip(energy,weights,empty))
    def norm_and_dv(N):
        Y=sum(w*n for w,n in zip(weights,N))
        D=sum(e*w*n for e,w,n in zip(energy,weights,N))
        # \partial_beta = -z\partial_z; derivative by quotient.
        X=Y/Z
        return X, -(D*Z-Y*Zp)/Z**2, -(D/Z-X*Zp/Z)
    count=0
    for k in range(1,30):
        nums=[[F((i+1)*(j+3)+k*(j+1),k+1) for i in range(5)] for j in range(4)]
        vals=[norm_and_dv(N) for N in nums]
        assert all(d==cov for x,d,cov in vals)
        (a,da,_),(b,db,_),(c,dc,_),(d,dd,_)=vals
        K=-(a*b)/(c*d)
        DK=-(da*b+a*db)/(c*d)+(a*b)*(dc*d+c*dd)/(c*d)**2
        assert DK==K*(da/a+db/b-dc/c-dd/d)
        count+=1
    return count

def radial_curl():
    # A(s)=s^2+2s, B(s)=3s−1: independently build component derivatives.
    count=0
    for x in product(range(-1,2),repeat=4):
        s=sum(t*t for t in x)
        B=3*s-1; A1=2*s+2; B1=3
        for rho,mu,nu in product(range(4),repeat=3):
            def d(i,j,k):
                return (2*x[i]*A1*(j==k)+2*x[i]*B1*x[j]*x[k]
                        +B*((i==j)*x[k]+x[j]*(i==k)))
            assert d(rho,mu,nu)-d(mu,rho,nu)==(2*A1-B)*(x[rho]*(mu==nu)-x[mu]*(rho==nu))
            count+=1
    return count

def rg_arithmetic():
    # Convention a=g²/(16pi²); two-loop color substitution in the memo.
    count=0
    for CA in range(2,10):
        TRnD=F(CA,2); CR=CA; beta0=3*CA; beta1=6*CA**2
        assert 4*CA*F(3,2)-beta0==3*CA
        gamma1=2*3*CA
        gamma2=4*(F(19,4)*CA**2-F(9,2)*CA*TRnD+3*CR*TRnD)
        assert gamma1-2*beta0==0 and gamma2==16*CA**2
        mismatch=-gamma2+2*beta1
        assert mismatch==-4*CA**2
        c=-F(2*CA,3)
        assert gamma2+2*beta0*c==2*beta1
        assert mismatch/(-2*beta0)==-c
        count+=1
    return count

if __name__=="__main__":
    n=derivative_ratio()+radial_curl()+rg_arithmetic()
    print("PASS",n,"exact finite algebra comparisons; no interacting integral or RG estimate tested")
