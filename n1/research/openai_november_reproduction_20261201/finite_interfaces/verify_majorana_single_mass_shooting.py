"""Exact finite-stage normalized shooting logic control, not interacting Wilson integration."""
import sympy as S
q=S.Rational
m,x=S.symbols("m x")  # x is displacement of beta from its center
P0=5+2*m+x
P1=-3-m+x
Z=P0+P1
Zref=q(7,3)
w=[P0,P1]
assert Z==2+m+2*x
assert S.simplify(sum(Zref*p/Z for p in w)-Zref)==0
assert Z.diff(m)==1 and Z.diff(x)==2
# Nontrivial both controls, each row has a different original signed source.
G=x+m/4-q(1,16)
F=m+x/3+q(1,20)
T=2+m/5-x/7
c=S.Matrix([q(1,3),2]); d=S.Matrix([-1,q(1,8)])
tau=(F*c+T*d)/2
defect=(F-m)*c+(T-1)*d
s=d-2*tau
assert 2*tau==d+m*c+defect
det=lambda a,b:S.Matrix.hstack(a,b).det()
def pool(row,i):
    v=S.Matrix([1+i,2-i])
    return S.simplify((P0*(row+P1*v)+P1*(row-P0*v))/Z)
rows=[c,d,tau,s,defect]
hrows=[Z*pool(row,i) for i,row in enumerate(rows)]
nrows=[S.simplify(Zref*row/Z) for row in hrows]
def fit(H):
    c,d,tau,*_=H
    return det(tau,d),det(c,d),det(c,tau)
P,W,H=fit(hrows)
PN,WN,HN=fit(nrows)
assert S.simplify(2*P/W-F)==S.simplify(2*H/W-T)==0
for i,j in zip((P,W,H),(PN,WN,HN)):
    assert S.simplify(j-i*(Zref/Z)**2)==0
mass=S.simplify(P/H)
A=S.simplify(2-W/H)
assert S.simplify(s+mass*c+A*tau)==S.zeros(2,1)
# Common scalar cancellation for exact derivatives of full projected quotient.
cts=0
for V in (m,x):
    assert S.simplify((2*P/W).diff(V)-(2*PN/WN).diff(V))==0
    assert S.simplify((2*H/W).diff(V)-(2*HN/WN).diff(V))==0
    cts+=2
a,b,d0,cg,Ekap,EF=1,q(1,4),1,q(1,3),q(1,16),q(1,20)
radius,sbeta=q(1,8),q(1,6)
mu=d0-b*cg/a
assert a*sbeta>Ekap+b*radius
assert mu==q(11,12) and mu*radius>EF+cg*Ekap/a
section=S.solve(G,x)[0]
reduced=S.factor(F.subs(x,section))
assert reduced.diff(m)==mu and reduced.diff(m)!=F.diff(m)
assert reduced.subs(m,-radius)<0<reduced.subs(m,radius)
mstar=S.solve(reduced,m)[0]
xstar=section.subs(m,mstar)
assert mstar==-q(17,220) and xstar==q(9,110)
tag={m:mstar,x:xstar}
assert G.subs(tag)==F.subs(tag)==mass.subs(tag)==0
assert H.subs(tag)>0 and T.subs(tag)>1
assert A.subs(tag)!=1 and S.simplify((s+A*tau).subs(tag))==S.zeros(2,1)
for mm,xx in [(-radius,-sbeta),(-radius,sbeta),(radius,-sbeta),(radius,sbeta)]:
    tag2={m:mm,x:xx}
    assert P0.subs(tag2)>0>P1.subs(tag2)
    assert Z.subs(tag2)>0 and W.subs(tag2)>0 and T.subs(tag2)>1
# Dropping the mixed response can predict shooting even when the section
# is a completely different constant-sign chart.
contra=S.factor((m+4*x+q(1,20)).subs(x,section))
assert contra.diff(m)==0 and contra>0
# Exact finite original AP Wilson toron mixed derivative, independent
# extraction from complete charged color and thermal momentum logs.
from math import comb
theta=S.symbols("theta",real=True)
toron=0
for j in range(4):
    a_j=m+2*j+1
    for charge in (-1,1):
        for thermal in (-1,1):
            angle=thermal*S.pi/2+charge*theta
            toron+=comb(3,j)*S.diff(S.log(1+a_j*a_j-2*a_j*S.cos(angle)),theta,2).subs(theta,0)
mix=S.simplify(toron.diff(m).subs(m,0))
assert mix==q(104544768,34328125)>0
print({"signed_two_history_compensation":True,"exact_derivative_invariance":cts,
       "common_root":[str(mstar),str(xstar)],"Schur_slope":str(mu),
       "physical_fit_coefficient_control":str(A.subs(tag)),
       "same_mass_regular":True,"dropping_cross_term_false_root_test":True,
       "true_fixed_history_mixed_toron":str(mix),"actual_Wilson_Haar_integral":False})
