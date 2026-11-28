from pathlib import Path
s=Path('wide_gate_corrected.py').read_text()
exec(compile(s[:s.index('di=u5and6')],'<verified same-law six sphere transfer>','exec'))
from itertools import combinations
# All six prior physical coordinates are genuinely free on every roster below.
# Restricting absent links to the same fixed I support changes the Wilson faces,
# but never discards integrated Pf dependence on the selected members.
B=[b7,b8,b9]; T=[t7,t8,t9]
assert F('.021')+2*F('.009')**2/(1-2*F('.059'))<F('.0212')
for n in (1,2,3):
 for j in combinations(range(3),n):
  relative={i: (len(set(j)&({1,2} if i==0 else {0}))) for i in j}
  # d absent variable neighbors create actual I staples instead.
  # 0 variable adjacent -> exact 6I; 1 -> 5I+q; 2 -> 4I+q+q'.
  def second(d):
   w={0:F(1),1:F(24,25),2:F(3,4)}[d]; k=48-16*d
   return 1-w+(4*w-1)/k
  def fourthcap(d):
   if not d:
    # Exact axial scale: E[(1-t^2)^2] = (15/k²)(1-4A/k)<=15/k².
    return F(15,48**2)
   return {1:fl,2:fc}[d]
  d1=sum(2*B[i]*T[i]*root(pf[i]*second(relative[i])) for i in j)
  if n==1:kk=F('.013')+2*F('.074')**2/(1-2*F('.074'))
  elif j==(1,2):kk=F('.0212')
  else:kk=Kc
  b,t=[root(sum(v[i]**2 for i in j)) for v in (B,T)]
  d2=4*b*t*kk*root(sum(pf[i]*fourthcap(relative[i]) for i in j))/(1-2*kk)
  ds=uold+d1+d2
  print([i+7 for i in j], 'old6',float(uold),'source pads',float(d1),float(d2),'interval',*[float(x) for x in sign(ds)])
def sign_exact(u,cr,Crest):
 j=4*cr*cr/((1-2*A)*(1-2*Crest)); lb=6*j/(1-j); BBw=1/(1-2*lb);Tot=Z*BBw
 def tr(x,t):
  return max(F(0),sqrt_bounds(x[0])[0]-t*BBw)**2/Tot,(sqrt_bounds(x[1])[1]+t*BBw)**2*Tot
 p=tr(P,F(1415,1000)*u);v=tr(V,u);n=tr((Q[0]-N0**2,Q[1]),u)
 return (1-odd*odd)*p[0]+v[0]-n[1],p[1]+v[1]-n[0]
for i,cr in enumerate(('.00167','.00112','.0026')):
 # Exact original six-vs-H projected block <.009.
 K7=F('.013')+2*F('.009')**2/(1-2*F('.059'))
 eta=2*K7
 R=((1+eta)/(1-eta))**4
 # Exact isotropic Wilson at k=48. Strict Bessel upper for A=I2/I1.
 def bi(n):
  y=F(24**n,factorial(n));s=y
  for j in range(1,150):
   y*=F(576,j*(j+n));s+=y
  r=F(576,150*(150+n))
  return s,s+y*r/(1-r)
 w=bi(2)[1]/bi(1)[0]
 assert F('.968')<w<F('.969')
 M2=F(3,48)*w;M4=F(15,48**2)
 d1=2*B[i]*T[i]*root(R*M2)
 d2=4*B[i]*T[i]*K7*root(R*M4)/(1-2*K7)
 cg=root(F('.00165')**2+F(cr)**2)
 nu=uold+d1+d2
 out=sign_exact(nu,cg,F('.074'))
 print('sharper actual seven-full roster',i+7,'drift',float(nu),'interval',*[float(x) for x in out])
 if i==0:assert F('-3.303e-6')<out[0]<out[1]<F('-2.59e-8')
 if i!=0:assert out[0]<0<out[1]  # fail closed: no statement about sign
