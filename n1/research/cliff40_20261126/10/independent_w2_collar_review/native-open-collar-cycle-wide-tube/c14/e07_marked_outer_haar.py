from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
J=json.loads(Path('e07_outer_anisotropic_ports.json').read_text())
conv=lambda z:(tuple(z[0]),z[1])
A=set(map(conv,J['active']));Q=set(map(conv,J['quiet_real_exterior']))
B=set(map(conv,J['busy_real_exterior']))
q,c,e,b=map(conv,J['true_marked_plaquette'])
assert e in B and e not in Q and len(Q)==941 and len(B)==4234
allsite=list(product(range(6),repeat=4))
sh=lambda x,a:tuple((v+(d==a))%6 for d,v in enumerate(x))
parent={v:v for v in allsite}
def root(v):
 while parent[v]!=v:
  parent[v]=parent[parent[v]]
  v=parent[v]
 return v
T=set()
for x,a in sorted(B-{e})+sorted(Q):
 u,v=root(x),root(sh(x,a))
 if u!=v:parent[u]=v;T.add((x,a))
assert len(T)==1295 and e not in T and not T&A
Qr,Br=Q-T,B-T
assert len(Qr)+len(Br)==3880 and e in Br
print('actual full exterior 4234 busy+941 quiet; gauge tree excludes marked e; residual',len(Qr),'quiet',len(Br)-1,'ordinary busy, 1 marked')
J2=json.loads(Path('e07_marked_num_window.json').read_text())
anchor=next(d for d in J2['windows']if F(d['t'])==F('3e-5'))
Dpath=json.loads(Path('e07_marked_den_window.json').read_text())
denport=F(Dpath['port']['all_active_port_inverse_upper']); a=F(3,100000)
Z=F(anchor['N_upper'])
G0=F('2.73'); aG=G0+G0*G0*2/(1-2*F('.044'))
Gs=aG/(1-2*a*aG); assert Gs<F('20')
gth=denport/(1-2*a*denport)
gL=40+16*gth; gLL=40+32*(gth+gth*gth)
d0=F('.0023')*(1+a*a*(gL*gL+gLL)/(2*(1-gL*a)))
pf_sp_sup=F(J2['pf_anchor_spatial_integrated_sup'])
mass=F(J2['signed_H_W_L1_upper'])*pf_sp_sup/(1-a*gL)
# Measured source bound transported from original anchor under all real marked changes.
gw=F('.000152')+a*F('.000180'); B0,FY=F('.001'),F('101.6')
r=F('1e-16'); R=F('1e-13')
dD=16*R+24*r
Gw=Gs/(1-Gs*dD); assert Gw<21
# Source-only variations separate from changed G and Pf.
ds=48*r; dY=(2*3530+2*F('50.8'))*r
dg=dY*Gw*(B0+ds)+FY*Gs*Gw*dD*(B0+ds)+FY*Gs*ds
pw=7776*Gs*dD/(1-Gs*dD); ww=1392*r
slope=pw+ww; assert slope<F('1e-5')
# Uniform drift after the actual marked move and all other real links,
# use |H| true absolute L1 here, not the signed q polynomial shortcut.
drift=mass*(dg+gw*slope)/(1-slope)
n=Z+drift; d=d0/(1-slope)
assert n<0 and 0<d
print('source perturbation bound',float(dg),'Pf log',float(pw),'Wilson log',float(ww),'weighted positive P*abs H*W upper',float(mass))
print('physical all-link collar raw N drift',float(drift),'raw N upper',float(n),'true D_upper',float(d),'ratio upper',float(n/d))
# S^3 unit-surface Haar in the chart w=(sqrt(1-x²-z²) cos(theta), x,
# sqrt(1-x²-z²)sin(theta), z) is dtheta dx dz/(2 pi^2).
# |x|,|z|<r/3 implies chord<r. All theta in (1e-5,3e-5).
assert F(2,9)*2<F(1)
tube=F('2e-5')*(2*r/3)**2/20
assert tube>F('1e-39')
assert r**3/24>F('1e-50') and R**3/24>F('1e-41')
# Signed density normalization cancels cutoff but measure is physical original uncut AP:
# Pf>=21^-7776, each Wilson>=e^-16, Z<=12^7776, so density >10^-(124416+3*7776).
Pfloor=39+50*(len(Br)-1)+41*len(Qr)+124416+3*7776
Pliteral=39+50*(len(B)-1)+41*len(Q)+124416+3*7776
assert n/d<-F('1e-12')
print('literal full-coordinates AP mass >10^-'+str(Pliteral),'with all 5175 links independently moved')
print('tube true Haar lower',float(tube),'original positive AP whole quotient collar probability >10^-'+str(Pfloor),'negative signed mass magnitude >10^-'+str(Pfloor+12))
receipt=dict(t_window=['1e-5','3e-5'],quiet=str(R),busy=str(r),quotient=dict(quiet=len(Qr),busy=len(Br)-1,marked=e,tree_len=len(T)),original_signed_N_upper=str(n),D_upper=str(d),ratio_upper=str(n/d),weighted_abs_mass_upper=str(mass),literal_AP_mass_exponent=Pliteral,original_AP_mass_exponent=Pfloor)
Path('e07_marked_outer_haar.json').write_text(json.dumps(receipt,indent=2))
