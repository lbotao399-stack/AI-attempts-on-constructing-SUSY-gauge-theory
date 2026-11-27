from fractions import Fraction as F
from math import isqrt,factorial
from collections import Counter
from pathlib import Path
# Reuse exact native graph/word guards, not old perturbation constants.
exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0])
p=((2,0,0,0),3); rr=((4,3,0,0),3)
assert ld&A=={p,rr}
mx=[]
for ti in (2,3):
 c=Counter()
 for z in L:
  if z[0] not in (ti,ti+1):continue
  for a,b in dirs:
   pl=plane(a,b)
   for k in range(4):
    if set(word(z,pl[k:]+pl[:k]))&{p,rr}:c[z[1:]]+=1
 mx.append((sum(c.values()),sum(u*u for u in c.values()),max(c.values()),len(c)))
# ||L||F at anchor: baseline 1.92*sqrt(216), sparse physical active change 2*sqrt(sum count²).
def ceilrt(x):
 a=isqrt(x);return a if a*a==x else a+1
L0=F(192,100)*15+2*max(ceilrt(sq)for _,sq,_,_ in mx)
print('exact native sparse clover count per J (leaves,sum site multiplicity squared,max,sites)',mx,'L_F bound',float(L0))
G0=39;Gnear=40
qmax=2; spatialmax=F('1.04') # separate from 48-node WJ degree7 analytic normalization rule
p_had=(1+F('.29')*spatialmax)**32*(1+F('.29')*qmax)**4
# First term exact signed compact q rule with actual original Schur and P_A bounds, not H L1.
assert '0.99367134' in Path('e07_nine_shared_1.txt').read_text() and '0.99367226' in Path('e07_nine_shared_2.txt').read_text()
rf=F('.995'); bm=F('.97')
ab=1/(1-F('1.50')*F('.00170'))**12
pc=rf*bm*ab
assert pc<F('1.04')
TV=F('4.189e-5'); H=F('.019')
assert sum(F(4**j,factorial(j))for j in range(11))>1/H
g0=L0*271*F('.001')
dg=3530*278*F('.001001')+L0*260000*F('.001001')+L0*271*48
# Dirac changes as in original patch. Physical edge variation of each active plaquette refined.
wlog=8*(48*3+5*6)
from re import search
def get(f,k):
 return next(x for x in Path(f).read_text().splitlines() if x.startswith(k))
nrs=[tuple(map(F,get('e07_t1_global_gate.txt','raw with uncut D').split()[4:6])),tuple(map(F,get('e07_t2_projected_gate.txt','raw with uncut D').split()[4:6]))]
Z=[(F('.95869813045305'),F('.95883704625718')),(F('.95869824155725'),F('.95883449172879'))]
def prod(a,b):return min(x*y for x in a for y in b),max(x*y for x in a for y in b)
N1,N2=map(lambda t:prod(*t),zip(Z,nrs))
ell=[F(get(f'e07_seam_nonaxial_pair_{i}.txt','native physical q=I rank24 point Pf log').split()[-1])for i in (1,2)]
dlog=ell[0]-ell[1]+F('2e-7')
for R in map(F,['1e-23','5e-23','1e-22','2e-22','3e-22','1e-21']):
 lP=F(7776*G0*24)/(1-G0*24*R)
 ep=1/(1-lP*R)
 ew=1/(1-wlog*R)
 gs=g0+dg*R
 # Original Q_x-Q_0 exact signed-polynomial projection, then genuine non-polynomial Wilson remainder.
 Qlip=pc*TV*ep*(dg+g0*lP)
 Wlip=p_had*H*gs*ep*wlog*ew
 DN=(Qlip+Wlip)*R
 DD=F('.0023')*(ep*ew-1)
 phys=1/(1-dlog-2*8*7722*4*R)
 pair=phys*(N1[1]+DN)+N2[1]+DN
 t1=(N1[0]-DN)/(F('.0023')+DD)
 t2=(N2[1]+DN)/(F('.0023')+DD)
 rq=pair/(F('.0023')+DD)
 print('R',float(R),'change numerator',float(DN),'Q and Wilson Lip',float(Qlip),float(Wlip),'D drift',float(DD),'t1 lower',float(t1),'t2 upper',float(t2),'pair upper',float(rq))
assert p_had<31000 and mx and N1[0]>0>N2[1]
print('true conditional spatial averaged Pf Hadamard',float(p_had),'fixed signed compact average Pf',float(pc),'literal Wilson active delta log',wlog)
