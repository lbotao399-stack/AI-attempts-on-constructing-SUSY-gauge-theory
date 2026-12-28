#!/usr/bin/env python3
"""Exact six-state common-frequency control. No physical Wilson values."""
from fractions import Fraction as F
import json

def sources():
    a,c=F(3,5),F(4,5)
    chi=[[F(0) for _ in range(6)] for _ in range(6)]
    b=[[F(0) for _ in range(6)] for _ in range(6)]
    chi[0][1]=chi[1][0]=b[0][1]=b[1][0]=F(1)
    for i,j,value in ((2,4,a),(2,5,c),(3,4,-c),(3,5,a)):
        chi[i][j]=chi[j][i]=value
    for i,j in ((2,4),(3,5)):
        b[i][j]=b[j][i]=F(1)
    return chi,b

def combination(x,y,a=F(1),b=F(1)):
    return [[a*xx+b*yy for xx,yy in zip(xr,yr)] for xr,yr in zip(x,y)]

def square(x):
    return [[sum((x[i][k]*x[k][j] for k in range(6)),F(0))
             for j in range(6)] for i in range(6)]

def direct_h(x,n,s,left,right):
    eigen=(F(1),x,F(1),x*x,x,x**3)
    z=sum((r**n for r in eigen),F(0))
    # Complete original trace with M=TJT, both ordered orientations.
    total=F(0)
    for i,r in enumerate(eigen):
        for j,v in enumerate(eigen):
            lm=r*v*left[i][j]
            rm=r*v*right[i][j]
            total+=r**(s-2)*v**(n-s-2)*lm*rm
    return total/(n**3*z)

def direct_q(x,n,t,left,right):
    return (direct_h(x,n,t-1,left,right)-direct_h(x,n,t+1,left,right))/2

def quantities(x,t):
    y=x**t
    sh=(1/x-x)/2
    sh3=(x**-3-x**3)/2
    q0=sh*(y-y*y)
    qn=q0*(1+y**6)
    qf=sh3*(y**3-y**6)+sh*(y**4-y**5)
    return y,sh,q0,qn,qf

def direct_case(x,t):
    n=3*t
    chi,b=sources()
    e=combination(chi,b,F(1),F(-1))
    unit=[[F(int(i==j)) for j in range(6)] for i in range(6)]
    assert square(chi)==unit==square(b)
    eigen=(F(1),x,F(1),x*x,x,x**3)
    divisor=n**3*sum((r**n for r in eigen),F(0))
    y,sh,q0,qn,qf=quantities(x,t)
    a,c=F(3,5),F(4,5)
    g=direct_q(x,n,t,chi,chi)
    mb=direct_q(x,n,t,b,b)
    cross=direct_q(x,n,t,chi,b)
    row=direct_q(x,n,t,e,chi)
    assert divisor*g==q0+a*a*qn+c*c*qf
    assert divisor*mb==q0+qn
    assert divisor*cross==q0+a*qn
    assert divisor*row==(a*a-a)*qn+c*c*qf
    assert g*mb-cross**2>0
    assert divisor**2*(g*mb-cross**2)==(1-a)**2*q0*qn+c*c*qf*(q0+qn)
    # Complete mixed product expansion, retaining both ordered terms.
    assert g==direct_q(x,n,t,e,e)+direct_q(x,n,t,e,b)+direct_q(x,n,t,b,e)+mb
    for lam,nu in ((1,0),(0,1),(1,-1),(1,-F(3,5)),(2,-3),(-3,2)):
        source=combination(chi,b,F(lam),F(nu))
        l=(lam+nu)**2+(a*lam+nu)**2
        assert l>0
        hh=direct_h(x,n,t,source,source)*divisor
        expected=((lam+nu)**2*(y+y*y)
                  +(a*lam+nu)**2*(y+y*y+y**7+y**8)
                  +(c*lam)**2*(y**3+y**6+y**4+y**5))
        assert hh==expected
        qq=direct_q(x,n,t,source,source)*divisor
        expected_q=(lam+nu)**2*q0+(a*lam+nu)**2*qn+(c*lam)**2*qf
        assert qq==expected_q
    return {"x":str(x),"t":t,"N":n,"R_over_G_display":float(row/g),
            "B_over_G_display":float(mb/g),"strict_gram":True,
            "source_combinations_checked":6,"complete_direct_trace":True}

def main():
    data=[direct_case(F(1,2),t) for t in (12,13,24)]
    data.append(direct_case(F(2592,2593),12))
    # Exact high-exponent scalar reduction of the complete six-state trace.
    x,t=F(2592,2593),5184
    y=x**t
    z=y*y*((x**-2+1+x*x)*(1+y+y*y)+y)/(1+y**6)
    q0_over_qn=1/(1+y**6)
    a=F(3,5)
    g_over_qn=q0_over_qn+a*a+(1-a*a)*z
    rho=(q0_over_qn+1)/g_over_qn
    row=(a*a-a+(1-a*a)*z)/g_over_qn
    assert -F(1,5)<row<-F(1,10)
    assert rho>1 and z<F(3,8)
    assert (1/x-x)/2==F(5185,13442112)
    assert (1-a)**2==F(4,25)
    assert 2/(1+a*a)==F(25,17)
    assert (a*a-a)/(1+a*a)==-F(3,17)
    print(json.dumps({"status":"PASS","arithmetic":"fractions.Fraction",
      "scope":"auxiliary six-state transfer only; physical scalar frequencies matched, no Wilson law",
      "direct_trace_instances":data,
      "endpoint_frequency":str(F(5185,13442112)),
      "large_exact_check":{"x":str(x),"t":t,"N":3*t,
        "R_over_G_strict_interval":["-1/5","-1/10"],"B_over_G_gt_one":True,
        "R_over_G_display":float(row),"B_over_G_display":float(rho)},
      "analytic_limits":{"B_over_G":"25/17","R_over_G":"-3/17",
        "all_nonzero_fixed_real_source_combinations":True},
      "small_cutoff_control":"At matching x and t=12 row is positive; no premature negativity asserted."
    },indent=2,sort_keys=True))

if __name__=="__main__":
    main()
