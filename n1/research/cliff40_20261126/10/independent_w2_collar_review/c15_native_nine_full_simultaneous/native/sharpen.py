from pathlib import Path
from hashlib import sha256
for p,h in {
 'unite.py':'95e707e52f29e0929949e1e73c2112e0c6ba1dd626e32f5b402d8a4fb6ae2d3b',
 'wide_gate_corrected.py':'22424cde1ae1d57d6813b0cb770501afc47e2a2ac0b7acd1886c370e79e7fb60',
 'native-leaf-certified.log':'26d923c1bb20dce4bf329f4775a1e50a81761ba85f97cd3444975b5e54714515',
}.items():
 assert sha256(Path(p).read_bytes()).hexdigest()==h,p
src=Path('unite.py').read_text()
i=src.index('for n in (1,2,3):')
k=src.index('def sign_exact')
m=src.index('for i,cr in')
exec(compile(src[:i]+src[k:m],'<actual bridge>', 'exec'))
# Bound old g leaves under the true jointly integrated Wilson group.
# U0=real(q2); y=1-U0. q2 law stochastically above tilt32.
EY=F(3,64);EY2=F(15,4*32**2)
# k_leaf²=2304-640y; reciprocal convex -> endpoint secant, y∈[0,2].
# 1-w<=y/8, |(12w-2)|<=10 for w>=.96.
lf_joint=EY2/64+10*EY/(8*32)+15*(F(1,2304)+(F(1,1024)-F(1,2304))*EY/2)
assert lf_joint<F('.0086')
# Cross g to (e1,e5,e6,H) composed from existing verified column groups.
assert sum(F(k)**2 for k in ('.000485','.0055','.0056','.009')) < F('.012')**2
restnorm=F('.074')
cg=2*F('.012')**2/(1-2*restnorm)
Kjoint=F('.0581')+cg;eta=2*Kjoint;Kdiag=F('.0123')+cg;
LP=24*Kdiag+6*eta**2/(1-eta)
Rjoint=exU(2*LP)
d4=16*Rjoint*(F(15,32**2)+2*lf_joint)
rr=sqrt_bounds(root(d4))[1]
k56=F('.0123')+2*F('.009')**2/(1-2*F('.074'))
R56=((1+2*k56)/(1-2*k56))**4
r5=root(R56/4)
u0=ug/sg*rr+(u5+u6)/ss*r5
print('g actual joint leaf fourth and projected total factor, old RMS',float(lf_joint),float(Rjoint),float(u0))
# e8 and e9 both full SU2 together, e7 physically fixed I.
assert F('.009')**2+F('.021')**2<F('.023')**2
k8p=F('.013')+2*F('.023')**2/(1-2*F('.074'))
eta=2*k8p; ew=((1+eta)/(1-eta))**4
M2=F(3,48)*F('.969');M4=F(15,48**2)
i=(1,2)
d1=sum(2*B[j]*T[j]*root(ew*M2) for j in i)
bp,tp=[root(sum(v[j]**2 for j in i))for v in (B,T)]
kp=F('.021')+2*F('.009')**2/(1-2*F('.059'))
d2=4*bp*tp*kp*root(2*ew*M4)/(1-2*kp)
u8=u0+d1+d2
print('ACTUAL EIGHT full original e1–e6,e8,e9, same Pf, source pads',float(d1),float(d2),'sign',*[float(x) for x in sign(u8)])

lo,hi=sign(u8)
assert F('-3.309e-6')<lo<hi<F('-1.88e-8')
for j in i:
 ki=F('.013')+2*F('.009')**2/(1-2*F('.059'))
 ep=2*ki; wi=((1+ep)/(1-ep))**4
 one=2*B[j]*T[j]*root(wi*M2)+4*B[j]*T[j]*ki*root(wi*M4)/(1-2*ki)
 lo,hi=sign(u0+one)
 assert F('-3.3e-6')<lo<hi<F('-2e-7')
 print('Single native old-six plus',j+7,'quartic',float(lo),float(hi))
