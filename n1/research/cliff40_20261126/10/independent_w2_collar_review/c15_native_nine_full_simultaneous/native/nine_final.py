from pathlib import Path
from hashlib import sha256
for k, v in {
 'g-certified.log':'04d99b53382a14852329e976cd5ec774a6885a3ef479a6ab6183640abf93aa32',
 'native_g_correct.py':'ee1a70a131ebaacc484d7d8bc76fb7db40f13188b9b9e435475f7d5357939873',
 'sharpen.py':'bd04c732fd001ca6e921642e15c1fedf4ee3bc05494a5488a82dc70c20415db2',
}.items(): assert sha256(Path(k).read_bytes()).hexdigest()==v,k
s=Path('sharpen.py').read_text()
exec(compile(s[:s.index('# e8 and e9 both')],'<verified native earlier triple>', 'exec'))
# True old g and new H stars each have identical Wilson conditional incidence given
# all outside fields: center 32 and both conditional leaf fields 8(5 I + q_center).
# lower derivative of twice logZ(k(u)) uniformly >F(127,10) -> axial scalar dominance kappa44.
assert 2*F(320,48)*(1-F(3,96))>F(129,10)
def bi(t,j):
 q=(t/2)**j/factorial(j);ss=q
 for k in range(1,150):
  q*=(t*t/(4*k*(k+j)));ss+=q
 r=(t*t/(4*150*(150+j)))
 return ss,ss+q*r/(1-r)
kap=F(449,10)
for t in [F(48),F(52)]:
 loA=bi(t,2)[0]/bi(t,1)[1];hiA=bi(t,2)[1]/bi(t,1)[0]
 if t==48:assert hiA<F('.969')
 if t==52:assert 2-(2+F(3,52))*hiA>F('.00136')
Alo=bi(kap,2)[0]/bi(kap,1)[1]
EY=1-Alo;EY2=2-(2+3/kap)*Alo
assert 0<EY<F(3,2*kap) and 0<EY2<F(15,4*kap**2)

A52hi=bi(F(52),2)[1]/bi(F(52),1)[0]
assert 2*(1-A52hi)-EY2>F('.05')
# E[(4w-1)A/k] subtracts 4 * E[(1-w) A/k].
# 1-w=(1-u²)/(26+10u) ≥ X_center/36 and A/k ≥ (.953125)/48.
Ls2=-F(4,36)*(1-F(3,64))/48*F('.05')+EY/8+3*F('.969')*(F(1,48)+(F(1,32)-F(1,48))*EY/2)
Ls4=EY2/64+10*EY/256+15*(1-4*(1-F(3,64))/48)*(F(1,2304)+(F(1,1024)-F(1,2304))*EY/2)
c2=[2*EY-F(".00136"),Ls2,Ls2];c4=[4*EY2,Ls4,Ls4]
# Recompute same genuine old g source drift against the new stronger scalar domination.
d4=16*Rjoint*sum(c4)
r0=sqrt_bounds(root(d4))[1]
old=ug/sg*r0+(u5+u6)/ss*r5
# Original H 3-edge simultaneous positive Pf. Conditional on all old6, resolvent
# correction <=dK and worst norm of H <=kH from actual compressed Gram,
# no approximation of Wilson H star or its coupling internal within the group.
dK=2*F('.009')**2/(1-2*F('.059'))
kH=F('.065')+dK
a=8*(F('.013')+dK)+24*kH*kH/(1-2*kH)
b=F('.0006')/2+8*dK
eps=F('.001')
alpha=a+b*b/(4*eps)
# |log Pf/Pf0| <= sum a X_i + b sqrt(X_i), X_i=sin^2(theta_i).
# Cauchy estimates XI*S against original joint Wilson, not independent leaves.
C=(exU(3*alpha)-1)/3
Qlo=1-3*eps-alpha*sum(c2)
assert Qlo>0
Qup=exU(3*eps)
r=[root(v) for v in c4]
p2=[Qup*(v+C*w*sum(r))/Qlo for v,w in zip(c2,r)]
p4=[Qup*exU(3*alpha)*v/Qlo for v in c4]
first=sum(k*root(v) for k,v in zip(co,p2))
second=4*Bc*Tc*kH*root(sum(p4))/(1-2*kH)
nu=old+first+second
print('Wilson 44 effective star second/fourth bounds',list(map(float,c2)),list(map(float,c4)))
print('true H Pf normalized moment bounds',list(map(float,p2)),list(map(float,p4)))
print('physical all nine source RMS old first second total',*map(float,(old,first,second,nu)))
print('physical all nine matched G4',*[float(x) for x in sign(nu)])
# Isolate what genuinely remains, without calling failure of bound an obstruction to actual sign.
# For this exact normalized variance padding the upper is increasing around its zero.
l,hb=F('.000228'),F('.000229')
assert sign(l)[1]<0<sign(hb)[1]
for _ in range(30):
 mm=(l+hb)/2
 if sign(mm)[1]<0:l=mm
 else:hb=mm
print('variance-transfer zero bracket source total',float(l),float(hb))
print('needed first H upper with verified other terms',float(l-old-second),float(hb-old-second))
assert F('-3.445e-6')<sign(nu)[0]<0<sign(nu)[1]<F('1.693e-7')
assert l-old-second<hb-old-second
# Verified original old g tangent slopes as well (all three <.0006).
assert sum('g-native-partition actual slope' in z for z in Path('g-certified.log').read_text().splitlines())==3
EY3=4+3/kap-(4+9/kap+12/kap**2)*Alo
L3=105*(F(1,48**3)+(F(1,32**3)-F(1,48**3))*EY/2)+7*EY/8*F(15,32**2)+7*EY2/64*F(3,32)+EY3/512
c6=[8*EY3,L3,L3]
# Case-by-case exact upper E X_i³ using axial B=1-t^2 and δ=1-w:
# X <= B+δ-2*sqrt(wδ)tY; the right is nonnegative. Averaging over
# conditional centered azimuth, cubes bounded by F3+7δF2+7δ²F1+δ³.
def four_full(k,d,diag):
 a=8*(diag+d)+24*k*k/(1-2*k)
 b=F('.0006')/2+8*d
 # Choose exact best fixed Young eps among a small declared rational grid.
 ret=[]
 for eps in [F(z,100000) for z in (2,5,10,20,50,100,200,500)]:
  aa=a+b*b/(4*eps); C=(exU(3*aa)-1)/3
  L=1-3*eps-aa*sum(c2)
  assert L>0
  ret.append(exU(6*eps+aa*sum(c2))*(sum(c4)+3*C*sum(c6)))
 return min(ret)
Sg=four_full(Kjoint,cg,F('.0123'))
Sh=four_full(kH,dK,F('.013'))
old2=ug/sg*root(root(16*Sg))+(u5+u6)/ss*r5
second2=4*Bc*Tc*kH*root(Sh)/(1-2*kH)
tx=old2+first+second2
print('sixth-moment controlled summed fourth g,H',float(Sg),float(Sh))
print('new old first H higher H total',*map(float,(old2,first,second2,tx)))
print('improved all-nine same-law G4',*[float(x) for x in sign(tx)])
p2=list()
for i in range(3):
 aa=[]
 for ee in [F(j,100000) for j in (2,5,10,20,50,100,200,500)]:
  A0=a+b*b/(4*ee)
  D=1-3*ee-A0*sum(c2)
  F2=(exU(3*A0)-1-3*A0)/9
  assert D>0
  # Xi*S² <= sum_j,k Xi Xj Xk; triple Holder bounded by true sixth.
  # Directed cube root via rational bisection.
  def cb(t):
   ll,hh=F(0),F(1)
   assert t<=1
   for _ in range(80):
    c0=(ll+hh)/2
    if c0**3<t:ll=c0
    else:hh=c0
   return hh
  z=cb(c6[i])*sum(map(cb,c6))**2
  aa.append(exU(6*ee+A0*sum(c2))*(c2[i]+A0*root(c4[i])*sum(map(root,c4))+F2*z))
 p2.append(min(aa))
fi=sum(c*root(p) for c,p in zip(co,p2))
cur=old2+fi+second2
print('repaid tilt using Bessel asymmetry final',float(fi),float(cur),*[float(x) for x in sign(cur)])

assert F('-3.322015e-6')<sign(cur)[0]<sign(cur)[1]<F('-1.4436e-10')
