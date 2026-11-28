from e07_kl_wide_x_macro_q8_global_arb import *
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text();exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
# mpmath original forward r→Q, native at real +1e-8 not m0.
switch(0);w=(iv.mpf(3)/5,0,0,iv.mpf(4)/5);pc,sc=pv[:2];pv=(pc,sc*iv.sqrt(iv.mpf(2)/5),0,sc*iv.sqrt(iv.mpf(3)/5));a=1-iv.mpf('2e-6')*read(RR['nodes'][1]);b=iv.sqrt(1-a*a)/iv.sqrt(3);R=(a,-b,b,b)
F=precontract({p:pv,q:w,x:(Xc,0,0,Xs),r:R})
u=[iv.mpf(0)for _ in range(4)]
for side,wire in enumerate((full,cap)):
 for _,_,f,w in wire:
  n,d=F(f);u[2*side]+=w*n;u[2*side+1]+=w*d
x0=Path('e07_kl_wide_x_macro_q8_global_wrad_3_+1_1_4.json')
z=next(v for v in json.loads(x0.read_text())['rows'] if (v['r'],v['n'])==(1,9))
for a,k in zip(u,('N','D','capN','capD')):
 d=read(z[k]); assert a.a<=d.b and d.a<=a.b
print('actual tilted-p m=0 w0=3/5 forward cold all 72 quiet atoms N,D,capN,capD overlap')
Path('e07_kl_wide_x_macro_q8_global_wrad_forward_check.json').write_text(json.dumps(dict(scope='actual tilted-p m0 w0=3/5 independent original mpmath r→Q all 72 atoms overlap Arb reverse, correct source x middle +color3 r middle cube direction(-,+,+)',pin=sha256(x0.read_bytes()).hexdigest(),N=[v._mpi_ for v in u]))+'\n')
