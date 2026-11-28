from e07_kl_wide_x_macro_q8_reverse_sparse import *
from time import monotonic
from hashlib import sha256
s=Path('e07_kl_wide_x_macro_q8_rfull_pilot_run.py').read_text()
exec(s[s.index('p_reader='):s.index('a=angular(Xc)[0]')])
import sys
mode=int(sys.argv[1]);sg=int(sys.argv[2]);assert (mode in (0,1) and sg in range(12)) or (mode==2 and sg in range(4))
xc=read(XX['nodes'][mode]);xr=iv.sqrt(1-xc*xc)
ct=iv.sqrt(3);xd=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]+[(i/ct,j/ct,k/ct)for i in (-1,1)for j in (-1,1)for k in (-1,1)]
Xfield=(xc,*(xr*v for v in xd[sg]))
oldax=(mode!=1 or sg<4)
W=[(i,j)for i in range(3)for j in range(12 if i<2 else 4)]
if not oldax:W.extend((i,j)for i in range(3)for j in (12,13))
v0=[(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]+[(i/ct,j/ct,k/ct)for i in (-1,1)for j in (-1,1)for k in (-1,1)]+[(1,0,0),(-1,0,0)]
R={}
for i,j in W:
 rc=1-iv.mpf('2e-6')*read(RR['nodes'][i]); rs=iv.sqrt(1-rc*rc)
 R[i,j]=(rc,*(rs*v for v in v0[j]))
init=monotonic();bind=pre_reverse({p:pv,q:w,x:Xfield});boot=monotonic()-init
print('reverse native setup',boot,'physical x',mode,sg,'r rows',len(W),flush=True)
u={k:[iv.mpf(0)for _ in range(4)]for k in W}
tim=[0,0]
for ich,nodes in enumerate((full,cap)):
 for ri,ai,quat,weight in nodes:
  start=monotonic();atom=bind(quat);tim[0]+=monotonic()-start
  start=monotonic()
  for k in W:
   v,w=atom(R[k]);u[k][2*ich]+=weight*v;u[k][2*ich+1]+=weight*w
  tim[1]+=monotonic()-start
  print('retained all coupled r',mode,sg,ich,ri,ai,flush=True)
out=dict(scope='joint x-r actual AP beta8 m0 pstar before angular pairing, true Q 36 full +36 cap with native same-law subtraction',xradial=mode,xangle=sg,aligned_preexisting=oldax,rows=[dict(r=i,n=j,N=z[0]._mpi_,D=z[1]._mpi_,capN=z[2]._mpi_,capD=z[3]._mpi_)for (i,j),z in u.items()],timings=dict(setup=boot,Q_per_node=tim[0]/72,r_per_atom=tim[1]/72/len(W)))
Path(f'e07_kl_wide_x_macro_q8_reverse_global_{mode}_{sg}.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['timings'],flush=True)
