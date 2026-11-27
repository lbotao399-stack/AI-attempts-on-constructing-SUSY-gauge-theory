"""Exact color-singlet mass cofactor on all sites of the full N=2 thermal operator.

Only one spatial link varies; all other links fixed to identity. This is
the derivative of the original oriented Pfaffian, not the Ward numerator.
"""
import json, math
from fractions import Fraction as F
import numpy as np
import sympy as s
from ward_sample import GAMMA, measure
from wilson_gauge import geometry, initial
from ward_shared_link import poly, power, moments

def exact():
    n=2; ns=n**4; geo=geometry(n); coord,plus,_=geo
    mu=1; a=0; b=int(plus[a,mu])
    eye=s.eye(4); gamma=s.Matrix(GAMMA[mu].astype(complex).tolist()).applyfunc(s.nsimplify)
    m0=s.Integer(1)
    # At identity, for the 2-site periodic spatial axes the two projectors
    # sum to one. The two opposite time hoppings differ by the thermal seam.
    B=s.eye(ns)*(4+m0)
    for i in range(ns):
        for v in (1,2,3): B[i,int(plus[i,v])]-=1
        B[i,int(plus[i,0])]+=1 if coord[i,0]==0 else -1
    # Opposite gamma0 eigenvalue gives transpose, each spin multiplicity two.
    Bdet=B.det(); G=B.inv(); H=G*G
    idx=[a,b]
    def small(X):
        return s.kronecker_product(X.extract(idx,idx),s.diag(1,1,0,0))+s.kronecker_product(X.T.extract(idx,idx),s.diag(0,0,1,1))
    Gs,Hs=small(G),small(H)
    x=s.symbols("x",real=True); z=s.symbols("z"); vals=[]
    for l in map(s.Rational,("1/3","1/2","1","2","3")):
        delta=s.zeros(8)
        delta[:4,4:]=-(l-1)*(eye-gamma)/2
        delta[4:,:4]=-(1/l-1)*(eye+gamma)/2
        A=s.eye(8)+Gs*delta
        v=A.det()
        vals.append((l,s.expand(l*l*Bdet**6*v),s.expand(l*l*Bdet**6*v*(6*s.trace(G)-s.trace(A.inv()*Hs*delta)))))
    def project(k):
        coeff=s.Poly(s.interpolate([(v[0],v[k]) for v in vals],z),z)
        assert coeff.nth(0)==coeff.nth(4) and coeff.nth(1)==coeff.nth(3)
        u=4*x*x-2
        return s.Poly(coeff.nth(2)+coeff.nth(3)*u+coeff.nth(4)*(u*u-2),x)
    return geo,mu,a,project(1),project(2)

def measure_check(geo,mu,a,P,C):
    # Independently ask the untouched original Schur/Pfaffian implementation.
    baseline=initial(2,np.random.default_rng(9),False)
    for rx,ry in ((1,0),(0,1),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(-8,17),F(15,17))):
        U=baseline.copy()
        U[a,mu,:]=[float(rx),0,0,float(ry)]
        f=lambda m:measure(U,geo,m)
        p,c=map(float,(P.eval(str(rx)),C.eval(str(rx))))
        z=f(1.0)
        assert z["sign"]==1 and abs(z["log_abs_pf"]-math.log(p))<3e-11
        assert abs((f(1.0001)["log_abs_pf"]-f(0.9999)["log_abs_pf"])/.0002-c/p)<3e-7

def main():
    geo,mu,a,P,C=exact(); measure_check(geo,mu,a,P,C)
    # Six incident Wilson factors, all identity staples. All dependence is
    # in the same x. Exact Haar integration, no product-rule point grid.
    w=power(poly(F(8),64),6)
    cp=[F(str(C.nth(i))) for i in range(C.degree()+1)]
    from check_fine_ward_cubature import convolve
    one=[F(1)]
    v=convolve(w,cp)
    q=[moments(p,one)[0] for p in (w,v,convolve(v,cp))]
    assert q[0]*q[2]>=q[1]**2 and q[1]>0
    j=dict(scope="N2 conditional oriented mass cofactor, not separated Ward",
      Pfaffian_coefficients=[str(P.nth(i)) for i in range(P.degree()+1)],
      mass_cofactor_coefficients=[str(C.nth(i)) for i in range(C.degree()+1)],
      beta=8,J=64,comparisons=5,moment_degree=len(w)-1+2*(len(cp)-1),
      Q0=str(q[0]),Q1=str(q[1]),Q2=str(q[2]))
    with open("mass-cofactor-q012.json","w") as out: json.dump(j,out,indent=2)
    print(json.dumps({k:v for k,v in j.items() if k not in ("Q0","Q1","Q2")},indent=2))

if __name__=="__main__":
    main()
