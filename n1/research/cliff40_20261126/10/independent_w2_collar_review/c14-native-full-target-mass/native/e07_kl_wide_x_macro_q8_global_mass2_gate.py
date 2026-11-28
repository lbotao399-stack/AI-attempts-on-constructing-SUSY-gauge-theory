from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
s=Path('e07_kl_wide_x_macro_q8_global_mass_gate.py').read_text()
exec(s[:s.index("x0=data(P)")].replace("U=F('1e-8')","U=F('1e-6')"))
# |Lm| from the old trace-norm-of-difference bound, and
# Tr(Gf²-G²)=Tr[(Gf-G)(Gf+G)], not mass even.
lmm=lm*(Jf+J)
ltmm=2*J*ltm
gmm=2*J**2*g;gtmm=6*J**2*gt
br=lmm+lm*lm
mix2=Pmax*((lt*br+ltmm+2*lm*ltm)*g+(2*lt*lm+2*ltm)*gm+br*gt+lt*gmm+2*lm*gtm+gtmm)
B2=mix2*ps*(1+Q)
S2=Path('e07_kl_wide_x_macro_q8_global_m8_join.json')
z=data(S2); assert z['mass']=='1e-8' and z['atoms']==83232
s0=iv(z['raw_secant'])
w=data(P); N0=iv(w['N']); h=F('1e-8')
exact_secant=( (iv(z['N'])[0]-N0[1])/h, (iv(z['N'])[1]-N0[0])/h )
assert s0[0]<=exact_secant[1] and exact_secant[0]<=s0[1]
s0=(max(s0[0],exact_secant[0]),min(s0[1],exact_secant[1]))
derivative=max(abs(s0[0]),abs(s0[1]))+B2*h/2
radius=F('1e-7')
nlow=N0[0]-radius*derivative-B2*radius*radius/2
nup=N0[1]+radius*derivative+B2*radius*radius/2
print('true second derivative cap',float(B2),'secant bounds',list(map(float,s0)),'inferred actual abs slope',float(derivative),'raw interval',float(nlow),float(nup))
assert nlow>0
dn=(d(w['D'][0][0])*(1-Lfull*radius),d(w['D'][1][1])/(1-Lfull*radius))
print('certified |m| max',float(radius),'original fixed w repaired interval',float(F(9837)*nlow/dn[1]),float(F(12001)*nup/dn[0]))
out=dict(scope='actual original complete x and r chart m real whole interval around zero; h anchored by exact Arb secant, no mass-even assumption',mass_radius=str(radius),analytic_U=str(U),d2_bound=str(B2),slope_bound=str(derivative),raw=[str(nlow),str(nup)],D=list(map(str,dn)),physical_repaired=[str(F(9837)*nlow/dn[1]),str(F(12001)*nup/dn[0])],inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (P,S,R,S2)})
Path('e07_kl_wide_x_macro_q8_global_mass2_gate.json').write_text(json.dumps(out,indent=2)+'\n')
