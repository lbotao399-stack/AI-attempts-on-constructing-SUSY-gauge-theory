from e07_kl_wide_x_macro_q8_global_arb import *
import e07_kl_wide_x_macro_q8_lib as L
from hashlib import sha256
Q2=((0,0,0,2),0)
Y=[Q2[0],nbr(*Q2)]
assert Q2 not in eds
Vports=ports|set(Y); Vpends=pends|set(Y)
for a in Vports:
 for b in Vpends:
  if (a,b) not in GF:GF[a,b]=L.gf(a,b)
# Reuse exact Arb directed reverse path; V is added in the joint base
# before either source C or configurations on Q and r are contracted.
bs=Path('e07_kl_wide_x_macro_q8_global_arb.py').read_text()
pre=bs[bs.index('def make_arb('):]
pre=pre.replace('h=halves_of(U,(p,q,x))','h=halves_of(U,(p,q,x)+( (Q2,) if Q2 in U else () ))')
exec(pre)
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text();exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
F=lambda a,b:iv.mpf(a)/b
# Literal inherited (not newly invented) p, x and r quadrature nodes.
X=(Xc,0,0,Xs)
a=1-iv.mpf('2e-6')*read(RR['nodes'][1]);b=iv.sqrt(1-a*a)/iv.sqrt(3);R=(a,-b,b,b)
# Same Q scalar or same V scalar doesn't force same original Pf/cofactor.
U=(F(4,5),F(3,5),0,0)
ang={'I':I,'parallel':(F(4,5),F(3,5),0,0),
     'perpendicular':(F(4,5),0,F(3,5),0),'antiparallel':(F(4,5),-F(3,5),0,0)}
base={p:pv,q:(F(4,5),0,0,F(3,5)),x:X}
result={}
for label,ax in ang.items():
 n,d=make_arb(base if label=='I' else base|{Q2:ax})(U)(R)
 c=sum(a*b for a,b in zip(U,ax))
 e0=8*(5*U[0]+5*ax[0]+c-11)
 wpair=cvv(iv.exp(e0))
 assert d.lower()>0 and wpair.lower()>0
 result[label]=(n,d,wpair)
 print(label,'true raw Wick cofactor and Pf',n,d,'actual pair Wilson weight',wpair)
old=result['I'];lhs=result['parallel'];rhs=result['perpendicular']
assert not lhs[0].overlaps(rhs[0]) and not lhs[1].overlaps(rhs[1])
assert max(result['antiparallel'][0].upper(),lhs[0].upper())<old[0].lower() or min(result['antiparallel'][0].lower(),lhs[0].lower())>old[0].upper() or not old[0].overlaps(lhs[0])
P=Path(__file__);files=[P,Path('e07_kl_wide_x_macro_q8_global_arb.py'),Path('e07_kl_wide_x_macro_q8_lib.py'),Path('e07_kl_wide_x_directed_fourier.json'),Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py')]
data=dict(scope='one true native original polarized-chart fixed physical field, not conditional averaged; four genuine Q2 configs; AP N6 beta8 m0 and old p/r/x quadrature, w scalar .8 and Q scalar .8, original Wick cofactor with two independent quiet-link perturbations',states={k:[out(x)for x in z]for k,z in result.items()},native_frozen={e:[out(cvv(a))for a in v]for e,v in (('p',pv),('q',base[q]),('x',X),('r',R),('Q',U))},pins={str(f):sha256(f.read_bytes()).hexdigest()for f in files})
Path('e07_kl_paired_quiet_native_anchor.json').write_text(json.dumps(data,indent=2)+'\n')
