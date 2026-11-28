from e07_kl_wide_x_macro_q8_global_arb import *
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text();exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
import sys
m,i,sg,mid=map(int,sys.argv[1:5]);assert sg in (-1,1) and mid in (0,1,-1,2)
mass={0:"0",1:"1e-8",-1:"-1e-8",2:"2e-8"}[mid]
switch(mid)
pc,ss=pv[:2]
pv=(pc,sg*ss*iv.sqrt(iv.mpf(2)/5),0,sg*ss*iv.sqrt(iv.mpf(3)/5))
assert m in range(3) and i in range(14 if m<2 else 6)
fn=Path(f'e07_kl_wide_x_macro_q8_global_polar_{mid}_{sg:+d}_{m}_{i}.json')
assert not fn.exists(), 'm8 row was already evaluated'
f3=iv.sqrt(3)
A=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]+[(i/f3,j/f3,k/f3)for i in (-1,1)for j in (-1,1)for k in (-1,1)]
xc=read(XX['nodes'][m]);xr=iv.sqrt(1-xc*xc);x0=(xc,*(xr*v for v in A[i]))
T=[(j,k)for j in range(3)for k in range(14 if j<2 else 6)]
R={}
for j,k in T:
 a=1-iv.mpf('2e-6')*read(RR['nodes'][j]);b=iv.sqrt(1-a*a);R[j,k]=(a,*(b*w for w in A[k]))
Z={k:[arb(0)for _ in range(4)]for k in T}
start=monotonic();bind=make_arb({p:pv,q:w,x:x0})
seen=set()
for cut,rule in enumerate((full,cap)):
 for a,b,q0,wt in rule:
  key=(cut,a,b);assert key not in seen;seen.add(key)
  atom=bind(q0);W=cvv(wt)
  for k in T:
   y,z=atom(R[k]);Z[k][2*cut]+=W*y;Z[k][2*cut+1]+=W*z
assert len(seen)==72
outj=dict(scope='actual native AP beta8 real signed mass, original directed reverse Q→r ARB balls, full+cap original quiet separately at pstar',mass=mass,p_sign=sg,xradial=m,xangle=i,elapsed=monotonic()-start,rows=[dict(r=j,n=k,N=out(v[0]),D=out(v[1]),capN=out(v[2]),capD=out(v[3]))for (j,k),v in Z.items()])
tmp=fn.with_suffix('.tmp');tmp.write_text(json.dumps(outj,indent=2)+'\n');tmp.replace(fn)
print('native p polar/mass x base',mid,sg,m,i,'seconds',outj['elapsed'],flush=True)
