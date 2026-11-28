from pathlib import Path
s=Path('exact_aniso_transfer.py').read_text()
exec(compile(s[:s.index('for rr,ss in')],'<previous true law>', 'exec'))
from itertools import product,combinations
from math import factorial
# Full proof replaces old support counts by genuine new edge and two H Wilson bonds.
e9=((0,3,1,4),2); ee=edges+[e9]; nn=set(ee); nfs=[set() for x in ee]
assert len({y for x,a in ee for y in (x,sh(x,a))})==18
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  for i,L in enumerate(ee):
   if L in v:
    nfs[i].add((x,a,b))
    if i>=6:
     assert not (v-nn)&nonflat
     assert all(k!=0 or y[0]!=1 for y,k in v-nn)
assert list(map(len,nfs))==[6]*9
assert all(not nfs[i]&nfs[j] for i,j in combinations(range(9),2) if (i,j) not in [(1,2),(1,3),(6,7),(6,8)])
assert nfs[6]&nfs[8]=={((0,3,1,3),2,3)}
assert nfs[6]&nfs[7]=={((5,3,1,3),0,2)}
# Re-pay the actual true fifth/sixth scope PF angular factors with
# all nine physical neighbors, not old unchanged Pf probabilities.
def exU(x,m=48):
 return sum(x**j/factorial(j) for j in range(m))+x**m/factorial(m)/(1-x/(m+1))
def epsPF(c):
 K=F('.0123')+2*c*c/(1-2*F('.074'))
 return exU(8*(2*K)/(1-2*K))
mf=16*(fc*epsPF(F('.057'))+2*fl*epsPF(F('.047')))
rg=sqrt_bounds(sqrt_bounds(mf)[1])[1]
rf=sqrt_bounds(F(1,4)*epsPF(F('.009')))[1]
# Derive base coefficients same chronological geometry as prior exact e1,g,5,6.
uold=ug/sg*rg+(u5+u6)/ss*rf
b9,t9=per(F('.00830'),F('.006'),F('.0026'),F('.0031'))
co=[2*b7*t7,2*b8*t8,2*b9*t9]
# Conditional H pair/tree complete Wilson radial exact angular reduction.
rooms=[(F(r),F(s)) for r,s in [('.13','.13'),('.16','.11'),('.17','.10'),('.18','.09'),('.20','.07'),('.21','.06'),('.22','.05'),('.24','.04'),('.25','.02')]]
def I(a,b,n,c):
 out=sum((-c)**j/F(factorial(j))*(b**(n+2*j+1)-a**(n+2*j+1))/(n+2*j+1) for j in range(28))
 err=c**28/F(factorial(28))*(b**(n+57)-a**(n+57))/(n+57)
 return out,out+err
# αlo=23, αhi=24. Bound radial sin^2 and account true U(1) directions integrated.
assert 24-2*F('.25')**2-13*F('.25')**2>23
HH=F('.065')+2*F('.009')**2/(1-2*F('.059'))
def hlog(radii):
 m=2*max(radii); z=HH*m
 sh=2*F('.009')**2/(1-2*F('.059'))
 return sum((F('.0006')+16*sh)*r+F('.208')*r*r for r in radii)/2+6*z*z/(1-z)
Bc=F('.0146');Tc=F('.0120');Kc=HH
xx=F('.0037');yy=F('.009')+F('.00165')*h*xx
w=2/(1-2*(F('.059')+F('.00165')**2*h))
assert F('.013')+F('.15')*h*xx+Brest*w*yy<Bc
assert F('.0105')+F('.11')*h*xx+Trest*w*yy<Tc
assert max(F('.059'),F('.065'))+F('.009')==F('.074')
assert F('.00165')**2+F('.00195')**2+F('.0026')**2<xx**2
ke=F('.013')+2*F('.048')**2/(1-2*F('.074'))
rad=F('.04')
assert F(2)/F('3.14')/F('47.75')**3<F('.0025')**2
assert F('.0025')*exU(F('.043'))<F('.00261')
assert F(8)*F('.25')**2/(2*(F(6)-F('.25')**2/2))<F('.043')
assert F(2)*F('.99')**2/(3*F(22,7))>F('.2')
sol=F('.2')*rad**3/(F('.00261')*exU(8*(3*rad**2+F('.25')*rad))*exU(8*(2*ke)/(1-2*ke))*Z)
assert sol>F('.003')
print('uniform actual ninth-link survival, observed conditional',float(sol))
for r9 in [F(s) for s in ('.02','.03','.04','.05','.06')]:
 l=F(0);num=F(0);den=F(0);ord2=F(0)
 for r,t in rooms:
  d=[(l,r),(F(0),t),(F(0),r9)]
  vu=[[I(a,b,j,23)[1] for j in (2,3,4)] for a,b in d]
  vl=[I(a,b,2,24)[0]*(1-b*b/6)**2 for a,b in d]
  m=2*max(r,t,r9)
  tmp=F(0)
  for k,j in product(range(3),repeat=2):
   seq=[int(i==k)+int(i==j) for i in range(3)]
   q=co[k]*co[j]
   for i,t2 in enumerate(seq):q*=vu[i][t2]
   tmp+=q
  dur=exU(hlog((r,t,r9)))
  num+=tmp*dur;den+=vl[0]*vl[1]*vl[2]/dur
  for i in range(3):
   val=dur
   for j,(a,b) in enumerate(d):val*=I(a,b,6 if i==j else 2,23)[1]
   ord2+=val
  l=r
 rms=sqrt_bounds(num/den)[1]
 # True uniform higher (>=2) order tail; still exact noncommuting resolvent.
 dmax=2*max(F('.25'),r9)
 tail=4*Bc*Tc*Kc*sqrt_bounds(ord2/den)[1]/(1-Kc*dmax)
 u=uold+rms+tail
 # Wilson splits exactly e1 / actual remainder. K_HH≤.074 and full D norm≤2.
 cr=F('.0037'); j=4*cr*cr/((1-2*A)*(1-2*F('.074'))); lb=6*j/(1-j); BBw=1/(1-2*lb);Tot=Z*BBw
 def tr(x,t):
  return max(F(0),sqrt_bounds(x[0])[0]-t*BBw)**2/Tot,(sqrt_bounds(x[1])[1]+t*BBw)**2*Tot
 p=tr(P,F(1415,1000)*u);v=tr(V,u);n=tr((Q[0]-N0**2,Q[1]),u)
 upper=p[1]+v[1]-n[0];lower=(1-odd*odd)*p[0]+v[0]-n[1]
 if r9==rad:
  assert F('-3.320e-6')<lower<upper<F('-4.1e-9')
  J=F(7,11)**3*den/(F('.0045')*F('.0032')**2*exU(12*(2*HH)/(1-2*HH))*Z)
  assert F(2)/F('3.14')/32**3<F('.0045')**2 and J>F('.0000112')
  print('joint positive observed conditional survival of entire selected triple',float(J))
 print('nine',float(r9),'source',float(uold),float(rms),float(tail),float(u),'quartic',float(lower),float(upper),flush=True)
