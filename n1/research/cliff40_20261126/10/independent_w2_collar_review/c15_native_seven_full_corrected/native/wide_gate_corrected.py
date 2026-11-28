from pathlib import Path
from hashlib import sha256
pins={
 'verify_ninth_radial.py':'6be9c076e0a93f1ba6bccdb81c5331b76efda1c078dbe3e941e2a6914b819429',
 'exact_aniso_transfer.py':'7d27765ee5b41905a1901f63bee0d5f455bed05334060b53ef02ca74a2e61312',
 'verify_correlated_caps.py':'c4d47358b12fc376a18d43104d9c0e04adfec87a9576bb6941aea744e8701a31',
 'collar_reference.py':'303ae3fc90df48de247292f1a8733e874945139b0ba223c781674eeafd1629af',
 'complement-certified.log':'a20952bc154374ddb3eefda625d748f29e00e6c8aa20bbd81c32d3ce2fbf899c',
 'native-nine-certified.log':'4c4cdde63d8ba207fe7a246386815f8a2d37a58de5742aa27114c49a9da37831'}
for p,h0 in pins.items(): assert sha256(Path(p).read_bytes()).hexdigest()==h0,p
s=Path('verify_ninth_radial.py').read_text()
exec(compile(s[:s.index("for r9 in")],'<actual mass and source>', 'exec'))
# Full sphere variation using native angular fourth and second moment pointwise conditional
# Cauchy. Need no equality/independence between the other conditional leaves.
def PF(c):
 e=2*(F('.013')+2*c*c/(1-2*F('.074')))
 return ((1+e)/(1-e))**4
def root(x):return sqrt_bounds(x)[1]
assert F('.021')**2+F('.060')**2<F('.064')**2
pf=[PF(F(v)) for v in ('.074','.064','.048')]
s2=[F('.25')+F('2')/16,F('.04')+F('2.84')/32,F('.04')+F('2.84')/32]
s4=[fc,fl,fl]
h1=sum(c*root(f*m) for c,f,m in zip(co,pf,s2))
h2=4*Bc*Tc*Kc*root(sum(f*m for f,m in zip(pf,s4)))/(1-2*Kc)
u5and6=(u5+u6)/ss*rf
u4=0
print('three full native R directional drift',float(h1),float(h2),'old 5,6',float(u5and6))
def sign(u):
 cr=F('.0037'); j=4*cr*cr/((1-2*A)*(1-2*F('.074'))); lb=6*j/(1-j); BBw=1/(1-2*lb);Tot=Z*BBw
 def tr(x,t):
  return max(F(0),sqrt_bounds(x[0])[0]-t*BBw)**2/Tot,(sqrt_bounds(x[1])[1]+t*BBw)**2*Tot
 p=tr(P,F(1415,1000)*u);v=tr(V,u);n=tr((Q[0]-N0**2,Q[1]),u)
 return (1-odd*odd)*p[0]+v[0]-n[1],p[1]+v[1]-n[0]
di=u5and6+h1+h2
print('actual six full alternate',float(di),*[float(x) for x in sign(di)])
assert F('-3.314e-6')<sign(di)[0]<sign(di)[1]<F('-1.128e-8')
coverage=F('.9922')
cv=u5and6+(h1+h2)/sqrt_bounds(coverage)[0]
print('ninth true uncapped complement (q9>.04) drift',float(cv),'quartic',*[float(x) for x in sign(cv)])
assert F('-3.318e-6')<sign(cv)[0]<sign(cv)[1]<F('-6.04e-9')
# With e2...e6 held, pure e1/H endpoint source bounds suffice; no dependence on 5,6.
direct=[]
for b,t,cr in [(F('.00643'),F('.00492'),F('.00167')),(F('.00687'),F('.00632'),F('.00112')),(F('.00830'),F('.006'),F('.0026'))]:
 direct.append(2*(b+F('.15')*h*cr)*(t+F('.11')*h*cr))
Gx=F('.065')+F('.0037')**2*h
GB=F('.013')+F('.15')*h*F('.0037')
GT=F('.0105')+F('.11')*h*F('.0037')
new1=sum(c*root(f*m) for c,f,m in zip(direct,pf,s2))
new2=4*GB*GT*Gx*root(sum(f*m for f,m in zip(pf,s4)))/(1-2*Gx)
print('clean native old5 held no old drift',float(new1),float(new2))
# Crucial: E depends only on e8/e9. The native e7 full conditional given
# every other link is *unchanged*, so its uniform moment costs no reweight.
w0=F('.47369')
nu0=direct[0]*root(pf[0]*s2[0])+sum(direct[i]*root(pf[i]*s2[i]/w0) for i in (1,2))
nu1=4*GB*GT*Gx*root(pf[0]*s4[0]+sum(pf[i]*s4[i]/w0 for i in (1,2)))/(1-2*Gx)
print('native deep-leaf union root unchanged: drift',float(nu0+nu1),'quartic',*[float(x) for x in sign(nu0+nu1)])
assert F('-3.252e-6')<sign(nu0+nu1)[0]<sign(nu0+nu1)[1]<F('-9.54e-8')
