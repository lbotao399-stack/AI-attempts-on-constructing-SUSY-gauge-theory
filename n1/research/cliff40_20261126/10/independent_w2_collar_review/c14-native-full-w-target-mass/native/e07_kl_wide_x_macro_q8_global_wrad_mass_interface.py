from fractions import Fraction as F
from pathlib import Path
import json
def d(v):s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
def up(v):return d(v[1])
def get(name):return json.loads(Path(name).read_text())
D=get('e07_kl_wide_x_macro_q8_global_wrad_mass_constants.json')
hi={'strong_free_K':'.385','strong_free_G_P_sq':'.159','p_free_G_P_sq':'.115','root_free_G_P_sq':'.087','p_to_strong':'.102','root_to_strong':'.301','p_local':'.296','C_x_sq':'5.000001','C_r_sq':'7.000001','B_p_unit_sq':'1.000000000001'}
assert all(up(D[k])<F(u)for k,u in hi.items())
assert F('.399')**2>F('.159') and F('.340')**2>F('.115') and F('.295')**2>F('.087')
C=F('1.192')*F('1.000000000001')
dr=F('.004002')
Rcu=get('e07_kl_wide_x_complete_r_radial_rule.json')
ps=up(Rcu['p_a'])/(1-F('2e-6'))
Q=up(get('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
m=F(1,41472)
h=F('1e-8')
def B(z,re,E):
 dd=1-2*z
 ls,lp,lo=(F(a)/dd for a in ('.399','.340','.295'))
 cs=F('.385')+z*F('.159')/dd
 cp=F('.102')+z*F('.399')*lp
 co=F('.301')+z*F('.399')*lo
 if cs*E>=1: return None
 bs=E/(1-cs*E);js=2/dd+ls*ls*bs
 if js*dr>=1:return None
 bw=dr/(1-js*dr)
 p0=lp+ls*bs*cp; o0=lo+ls*bs*co
 jp=p0/(1-js*dr);jo=o0/(1-js*dr)
 jl=F('.296')+z*F('.115')/dd+bs*cp*cp+bw*p0*p0
 # Strong q eight, x/Q sixteen; weak p/r sixteen. Weyl singular-value
 # inequality then Pf square root. Interpolation in +p/-p rank8.
 P=(1+cs*re)**4*(1+cs*F('1.06'))**8*(1+js*dr)**8
 return P*(8*jl*C*jo+2*C*jp*jo)*ps*(1+Q)
Mo=get('e07_kl_wide_x_macro_q8_global_wrad_moments.json')
S=[F(9,25),F(16,25),((1-F('.00000025')**2)/(1+F('.00000025')**2))**2]
W=[]
for j,x in enumerate(S):
 y,z=[v for i,v in enumerate(S)if i!=j]
 ex=[F(y*z),-(y+z),F(1)];dm=abs((x-y)*(x-z))
 # use exact endpoint rationals (no host floating assumptions).
 hi=sum(max(t*d(I[0]),t*d(I[1])) for I,t in zip(Mo['H'],ex))
 lo=sum(min(t*d(I[0]),t*d(I[1])) for I,t in zip(Mo['H'],ex))
 W.append(max(abs(lo),abs(hi))/dm)
M0=F('.000174593') # actual certified old wstar strong x/Q disk .25
def comb(z):
 L=[B(z,F('1.6'),F('1.6')),B(z,F('1.2'),F('1.2'))]
 if None in L or z>F('.25'):return None
 return sum(v*w for v,w in zip([*L,M0],W))
V=[]
for j in range(6,26):
 r=F(j,100);v=comb(r)
 if v is not None:V.append((v*r/(r-m)*((m+2*h)/(r-2*h))**4,r,v))
R=min(V)
r4=R[0]; r5=R[2]*R[1]/(R[1]-m)*((m+2*h)/(R[1]-2*h))**5
# Original full-angle denominator curvature preserves positive Pf branch
# even for real target masses, independent of any interpolated marked law.
ds=4*m/(1-2*m);k=F('.476')+ds
assert 2*k<1
dm=20*(2*ds)/(1-2*k)
print('signed q Vandermonde weight absolute bounds:',*[float(i)for i in W])
print('physical real all-angle log-denominator mass drift upper',float(dm))
print('best exact Cauchy R,M, degree3/4 no-derivative remainder',float(R[1]),float(R[2]),float(r4),float(r5))
Path('e07_kl_wide_x_macro_q8_global_wrad_mass_interface.json').write_text(json.dumps(dict(scope='complex holomorphic same-law post-q-join raw numerator budget only; fresh shifted-mass w rows not yet measured',R=str(R[1]),M=str(R[2]),rem4=str(r4),rem5=str(r5),real_all_mass_D_log_margin=str(dm),min_nonzero_mass_nodes_cubic=3,min_nonzero_mass_nodes_quartic=4,per_each_mass_fresh_3over5_4over5_atoms=204*34*72),indent=2)+'\n')
