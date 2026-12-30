import sympy as S,runpy
m=runpy.run_path('/tmp/np_qdensity/check_overlap_q_hessian.py');G=[S.Matrix(x.tolist()).applyfunc(S.nsimplify)for x in m['G']];Ga=S.Matrix(m['Gamma'].tolist()).applyfunc(S.nsimplify);I=S.eye(4);i=S.I
z,s=S.symbols('z s',positive=True);sig=s*s
Pplus=(I+Ga)/2;Pminus=(I-Ga)/2
r=sig/z;cs=(1-z*z)/(1+z*z);sn=2*z/(1+z*z)
# 3 here is L, external soft s0=1/sqrt(L); generalized L factor in Y2
L=S.symbols('L',positive=True)
Y=S.zeros(4)
for b in [1,-1]:
 H=Ga*(-cs*I+i*b*sn*G[0]);Pp=(I+H)/2;Pm=(I-H)/2
 Hb=Ga*((1-r*r)*I+2*i*b*r*G[0])/(1+r*r);C=I-Hb
 Rf=Pplus+s*Pminus;Rg=s*Pplus+Pminus;Z=Rf*Pp*Rf+Rg*C*Rg;D=S.simplify(Rf*Z.inv()*Rf)
 H1=i*Ga*(G[2]+b*i*G[3]);Pin=Pm*H1*Pminus/2;Pout=Pplus*H1.conjugate().T*Pp/2
 P2=Pplus*H1.conjugate().T*(Pm-Pp)*H1*Pminus/2
 Y+=L*(P2-2*Pout*D*Pin)
F=S.factor(-S.trace(G[1][:2,2:].conjugate().T*Y[:2,2:])/6)
print('f=',F)
print('series=',S.series(F,z,0,5))
