from fractions import Fraction as F
from pathlib import Path
exec(Path('e07_outer_quiet_geometry.py').read_text())
get=lambda f,l:next(x for x in Path(f).read_text().splitlines() if x.startswith(l))
def prod(a,b):return min(x*y for x in a for y in b),max(x*y for x in a for y in b)
nrs=[tuple(map(F,get(k,'raw with uncut D').split()[4:6]))for k in ('e07_t1_global_gate.txt','e07_t2_projected_gate.txt')]
Z=[(F('.95869813045305'),F('.95883704625718')),(F('.95869824155725'),F('.95883449172879'))]
N1,N2=map(lambda t:prod(*t),zip(Z,nrs))
N1b,N2b=[prod((F('.94801'),F('.96969')),n)for n in nrs]
ell=[F(get(f'e07_seam_nonaxial_pair_{i}.txt','native physical q=I rank24 point Pf log').split()[-1])for i in (1,2)]
dlog=ell[0]-ell[1]+F('2e-7')
# True R-family doesn't read Wilson, local direct source or marked coordinate chart.
Amax=F('.995'); wm=F('.97'); Bop=F('1.50'); T=F('.00170')
pc=Amax*wm/(1-Bop*T)**12
# Raw true g of *every* original signed A compact point and positive compact B point.
# Actual prior natively checked |g_A|<8.4e−8, ||S||F||Y||F<7.5e-6 and ||e_g||F<.022.
gd=F('8.4e-8')+F('7.5e-6')*F('.022')*Bop/(1-Bop*T)
assert gd<F('4e-7') and pc<F('1.04')
aq=F('4.189e-5'); H=F('.019'); pfq=F('32.008899'); L=F('50.8')
assert '32.008898044954854' in Path('e07_outer_radius_q24_gate.txt').read_text()
gwide=L*271*F('.001')
r=F('4e-20'); sqrt12=F('3.465'); assert sqrt12**2>12
X=[]
for R in map(F,['5e-16','1e-15','2e-15','3e-15','4e-15','5e-15']):
 # All 8 physical hop shifts across quiet group; only the busy temporal q may move by 3r.
 dD=16*R+24*r
 lp=F(7776)*39*dD/(1-39*dD)
 assert F(39)/(1-39*dD)<40 and lp<F('1e-6')
 dp=sqrt12*(2*39*40*dD+2*r*39)
 dg=3530*r*278*F('.001001')+L*dp*F('.001001')+L*271*48*r
 ep=1/(1-lp); lw=1392*r; ew=1/(1-lw)
 # Exact unchanged quiet Wilson factors and actual direct source legs. Keep Q Pf drift even for quiet.
 hnq=pc*aq*ep*(dg+gd*lp)
 hnw=pfq*H*(gwide+dg)*ep*lw*ew
 DN=hnq+hnw; DD=F('.0023')*(ep*ew-1)
 phys=1/(1-dlog-2*8*7722*4*R)
 num=lambda p,q:phys*(p[1]+DN)+q[1]+DN
 n=num(N1,N2); nb=num(N1b,N2b)
 assert N1[0]>DN and N2[1]<-DN
 den=F('.0023')+DD
 print('anisotropic actual radii busy,quiet',float(r),float(R),'Dirac d',float(dD),'signed cofactor,Wilson errors',float(hnq),float(hnw),'all N drift',float(DN),'positive t1 ratio>',float((N1[0]-DN)/den),'negative t2 ratio<',float((N2[1]+DN)/den),'matched ratio upper',float(n/den),'broad upper',float(nb/den))
 X.append((R,n/den,nb/den))
R=F('2e-15'); n,nb=next((a,b)for x,a,b in X if x==R)
assert max(n,nb)<-F('1e-14')
# Sphere cap ratios: true tiny-radii Haar cap is within factors .998 and 1.001 of (2/3pi) r³.
# For each residual quiet coordinate new/old >10^13; busy new/old >10^-1.
old=F('8e-20')
assert F('.99')*(r/old)**3>F(1,10)
assert F('.99')*(R/old)**3>10**13
k=13*len(qr)-len(br); assert k==7376
# Original-local positive AP density perturbations each <factor 2; use factor4 for ratios.
assert len(qr)==804 and len(br)==3076
print('whole matched anisotropic original rooted-AP patch probability gain >10^'+str(k-1),'from same actual old r=8e-20 patch')
# Disjoint probes: one rooted physical quiet coordinate, allowed radius R.
# centers are left translates by exact rational Cayley ±R/4; then an R/8 cap at each.
tau=R/4
assert 4*tau*tau/(1+tau*tau)<(R/2)**2
assert 16*tau*tau/(1+tau*tau)**2>(R/2)**2
assert F('.99')/8**3>F('1e-3')
hold=sorted(qr)[0]
print('two independently displaced disjoint true holdout caps at',hold,'each r=R/8 old-active free; each keeps >1e-4 of larger original AP patch')
# Numeric proof-of-positive floor: for one quiet cap, R³/24 >10^-46; busy r³/24>10^-60.
assert R**3/24>F('1e-46') and r**3/24>F('1e-60')
f=46*len(qr)+60*len(br)+124416+7776*3
print('whole true larger AP patch mass >10^-'+str(f),'signed matched union magnitude >10^-'+str(f+14),'disjoint holdout signed magnitudes each >10^-'+str(f+18))
