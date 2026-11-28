from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import json
iv.dps=40
rd=lambda z:iv.make_mpf(tuple(tuple(v)for v in z))
q=Path('e07_kl_wide_x_true_quiet_count.json')
a=Path('e07_kl_wide_x_directed_fourier.json')
b=Path('e07_kl_wide_x_frozen_mass_one_secant.json')
Q=json.loads(q.read_text())
n=len(Q['quiet']); d=Q['max_degree'];assert n==835 and d==7
g=[[rd(z)for z in v]for v in json.loads(a.read_text())['values']]
assert len(g)==1296
norm=lambda c:(abs(c[0])+iv.sqrt(sum(v*v for v in c[1:]))).b
assert norm(g[0])<iv.mpf('.235')
assert all(norm(v)<iv.mpf('.062')for v in g[1:])
# Near physical true x Gaussian nodes, adjoint defect norm <=1.06.
L0=F('.297'); XC=F('.470'); D=F('1.06')
z=1-L0*D
# Exact Parseval for the true two adjacent dir3 endpoint sites:
# G_f^*G_f=G_fG_f^*=I/(w^2+sum sin^2 p), including true AP momentum.
from itertools import product
c=iv.sqrt(3)/2; k=iv.mpf(1)/2
CS=[1,c,k,0,-k,-c,-1,-c,-k,0,k,c]
SN=[CS[(3-i)%12]for i in range(12)]
a0=iv.mpf(0); a1=iv.mpf(0)
for mom in product(range(6),repeat=4):
 kk=[2*a+int(i==0)for i,a in enumerate(mom)]
 w=4-sum(CS[y]for y in kk)
 d0=iv.mpf(w*w+sum(SN[y]*SN[y]for y in kk))
 a0+=1/d0; a1+=CS[kk[-1]]/d0
g2x=(a0+abs(a1))/1296
assert g2x.b<iv.mpf('.115')
# The same bound on both arms of Woodbury; no global norm product here.
Jx=2+F('.115')*D/z; Lx=L0+XC**2*D/z
# AP free ||G||≤2. Near-identity rest p/r/q, true w tube, m incl,
# and all current quiet moves are covered by B=0.0073.
rho=F('1e-9')
B=F('.0073')
assert 2*F('.003601')+F('1.001e-6')+F('2.6e-9')+14*rho<B
J=F('2.22'); L=F('.68')
assert Jx/(1-Jx*B)<J
assert Lx+Jx**2*B/(1-Jx*B)<L
# Use original w-tube transport authenticated frozen C/S/P guards.
C=F('1.7'); GS=F('.000551'); PF0=F('1.021')
res=14*rho
dA=C*J**2*res
dB=GS*J*res
pmax=PF0/(1-7776*J*res/(1-J*res))
assert pmax<F('1.023') and F('1.5e-7')+2*C*dB<F('1.6e-7')
gcap=F('1.6e-7')
# Evaluate all local endpoint factors at a common frozen field,
# then give each axis harmless uniform G-motion slack. sqrt(n*d)<77.
assert n*d<77**2
x0=C*J; y0=GS
Psum=d*x0*y0+77*(x0*dB+y0*dA)+n*dA*dB
assert Psum<F('.01457')
l1=4*L*2+48*4*rho
l2=4*(4*L+4*L**2)+48
# g derivatives are on quiet source-independent links.
g1=4*Psum
g2=2*(4+8*L)*Psum
Hsum=pmax*(g2+2*l1*g1+n*(l2+l1*l1)*gcap)
assert Hsum<F('1.1')
half=F(3,10)*rho*rho/(1-rho*rho/4)
pad=Hsum*half
margin=F('4.42253e-18')-pad
assert margin>F('4e-18'); assert F('5.00698e-19')-pad>F('2.1848e-19')
out=dict(scope='physical 835 all-angle quiet caps, rotating true w tube, |m|<=1e-9, full original x, all other axes frozen',count=n,incidence=d,operator_G=float(J),local_endpoint_G=float(L),factor_total=float(Psum),weighted_hessian_sum=float(Hsum),pad=float(pad),strict_margin=float(margin),extended_mass='2.6e-9',extended_margin_lower='2.1848e-19',source={p.name:sha256(p.read_bytes()).hexdigest()for p in (q,a,b)})
Path('e07_kl_wide_x_quiet_hessian_refined.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
