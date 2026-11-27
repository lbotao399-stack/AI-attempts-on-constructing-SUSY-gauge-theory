from fractions import Fraction as Q
from math import log
r=Q(1,10**28); V=1296; P=6*V; D=12*V
assert Q(12,5)+Q(12,5)**2*2/(1-Q('0.402'))<24
assert 24/(1-24*24*r)<30
assert (1+Q('0.402'))**6<8 # baseline Pf relative
Lpf=Q(D,2)*30*24
Lw=8*P*12
assert Lpf+Lw<Q('6400000')
# single native r rows sum identities, in units of maximum original quaternion exterior chord r.
L_D=60*2*36; assert L_D==4320 # sqrt(6*216)=36
L_B=84
M0=576*30*7
Lm=(2*L_D+288*6)*30*7+576*30*30*24*7+576*30*L_B
assert Lm<10**8
Ld=8*2*6400000
assert 9*Lm+M0*Ld<2*10**13
assert (Q('3.250e-11')*Q('.0023')-2*10**13*r)/Q('.0024')>Q('3.0e-11')
# Bound the normalized AP mass with elementary outward natural logs.
# ln10<2.303, ln5<1.610, ln19.2<2.956, ln(1/.0022)<6.12.
def ex(x,N=120):
 a=Q(1);s=a
 for i in range(1,N+1):a*=x/i;s+=a
 return s
for y,b in ((10,'2.303'),(5,'1.610'),(Q('19.2'),'2.956'),(Q(1)/Q('.0022'),'6.12')):
 assert ex(Q(b))>y
mass_penalty=5183*(84*Q('2.303')+Q('1.610'))+7776*Q('2.956')+100+Q('6.12')
assert mass_penalty<1040000
assert ex(Q(25))>Q(1)/Q('3.0e-11')
assert 8*P*Q('0.044')**2/2<100
print('two native fibers: strict uniform neighborhood conditional sign <-3e-11')
print('full original AP exterior mass > exp(-1040000); negative contribution magnitude > exp(-1040025)')
print('r',float(r),'directed loss cap',float(mass_penalty),'numerator perturb upper',float(2*10**13*r))
