from e07_kl_wide_x_macro_q8_global_arb import *
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text();exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
start=monotonic();X=(Xc,0,0,Xs);bind=make_arb({p:pv,q:w,x:X});print('ARB cold setup',monotonic()-start,flush=True)
rc=1-iv.mpf('2e-6')*read(RR['nodes'][1]);rs=iv.sqrt(1-rc*rc);r0=(rc,-rs/iv.sqrt(3),rs/iv.sqrt(3),rs/iv.sqrt(3))
N=[arb(0)for _ in range(4)]
for z,rule in enumerate((full,cap)):
 for i,j,q0,wgt in rule:
  A=bind(q0);a,b=A(r0)
  N[2*z]+=cvv(wgt)*a;N[2*z+1]+=cvv(wgt)*b
J=json.loads(Path('e07_kl_wide_x_macro_q8_rfull_1_7.json').read_text())
assert all(v.overlaps(cvv(read(J[k])))for v,k in zip(N,('N','D','capN','capD')))
print('ARB cold 72 actual original m0 Q overlap',monotonic()-start,N)
Path('e07_kl_wide_x_macro_q8_global_arb_cold.json').write_text(json.dumps(dict(scope='actual cold m0 q full & cap at native r1 direction7, x middle +axis3',elapsed=monotonic()-start,N=[out(v)for v in N]))+'\n')
