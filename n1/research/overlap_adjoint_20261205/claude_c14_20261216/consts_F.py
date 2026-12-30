import math
q=97/98
# holomorphy: ||B(Z)|| <= q + (28 eps + 4 eps^2)/49 < 1
eps_star=(-28+math.sqrt(28**2+8))/8; print("eps_* =",eps_star," zeta_0=log(1+eps_*)=",math.log(1+eps_star))
for e1 in [1/240,1/120]:
    qp=q+(28*e1+4*e1*e1)/49
    Ap=(1/14)*(2/(1-qp)+(28+4*e1)/7/(1-qp)**2)
    print(f"eps1={e1:.5f} zeta1=log(1+eps1)={math.log(1+e1):.6f} q'={qp:.6f} A'={Ap:.1f} c_F'=1/2+A'/4={0.5+Ap/4:.1f}")
A=(1/(7*q))*(1/(1-q)+2*q/(1-q)**2); print("A=",A)
# fibre diameter in Lie coords y (U=exp(i y.sigma)): ||U-U'||<=1/60 -> 2 sin(|y|/2)<=1/60
print("fibre diam |y| <= 2 asin(1/120)=",2*math.asin(1/120))
print("Wilson factor exponent per plaquette beta/28800; 6 plaq: beta/4800; on B_T: 3/(4800 pi^2)=",3/(4800*math.pi**2))
print("eps(x) for |y|=diam: ||Ad-1||=2 sin(|y|)... =",2*math.sin(2*math.asin(1/120)))
