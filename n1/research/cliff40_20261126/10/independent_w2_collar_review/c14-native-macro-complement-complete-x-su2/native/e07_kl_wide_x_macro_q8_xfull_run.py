from e07_kl_wide_x_macro_q8_precontract import *
p_reader=Path('e07_kl_wide_x_macro_quiet_receiver.py').read_text()
exec(p_reader[:p_reader.index("small=P(")])
PP=json.loads(Path('e07_kl_wide_x_p_gaussian_one_node.json').read_text())
RR=json.loads(Path('e07_kl_wide_x_complete_r_radial_rule.json').read_text())
XX=json.loads(Path('e07_kl_wide_x_true_gauss3.json').read_text())
pv=(read(PP['p_cos']),read(PP['p_sin']),0,0); w=cay('.00000025',3)
phi=(1+iv.sqrt(5))/2; norm=iv.sqrt(1+phi*phi)
axis=[(0,a,b*phi)for a in (-1,1)for b in (-1,1)]+[(b*phi,0,a)for a in (-1,1)for b in (-1,1)]+[(a,b*phi,0)for a in (-1,1)for b in (-1,1)]
def angular(b):return [(b,*(iv.sqrt(1-b*b)*u/norm for u in v))for v in axis]
iv.dps=43
Xc=read(XX['nodes'][1]); Xs=iv.sqrt(1-Xc*Xc)
Sp=json.loads(Path('e07_kl_wide_x_macro_quiet_radial.json').read_text())
def wire(d,small):
 out=[]
 for i,(z,k) in enumerate(zip(d['nodes'],d['weights'])):
  b=read(z)
  if small:b=1-iv.mpf('5e-7')*b
  out.extend((i,j,qv,read(k)/12)for j,qv in enumerate(angular(b)))
 return out
full=wire(XX,False); cap=wire(Sp,True)
def solve(cache_atom,nodes):
 N=iv.mpf(0);D=iv.mpf(0)
 for i,j,a,k in nodes:
  n,d=cache_atom(a);N+=k*n;D+=k*d
 return N,D
a=angular(Xc)[0];Rc=1-iv.mpf('2e-6')*read(RR['nodes'][1]);Rs=iv.sqrt(1-Rc*Rc)
stand=cache({p:pv,r:(Rc,Rs,0,0),q:w,x:a})
legacy=json.loads(Path('e07_kl_wide_x_macro_quiet_FULL_joint.json').read_text())
for item in (full[0],full[14],full[-1]):
 i,j,uq,k=item;b=legacy['tape'][i*12+j]['pairs'][0]
 for v,u in zip(stand(uq),map(read,b)):
  assert v.a<=u.b and u.a<=v.b
print('PASS three directed cached comparisons to native 40x40 parent tape',flush=True)
import sys
az=int(sys.argv[1]);xi=int(sys.argv[2]);assert az in range(12) and xi in (0,2)
Xc=read(XX['nodes'][xi]);Xs=iv.sqrt(1-Xc*Xc)
a=1/iv.sqrt(3)
directions=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]+[(i*a,j*a,k*a)for i in (-1,1)for j in (-1,1)for k in (-1,1)]
x_anchor=(Xc,*(Xs*v for v in directions[az]))
OUT=Path(f'e07_kl_wide_x_macro_q8_xfull_{xi}_{az}.json');totalN=iv.mpf(0);totalD=iv.mpf(0);v=[]
for i,(a,z) in enumerate(zip(RR['nodes'],RR['weights'])):
 Rc=1-iv.mpf('2e-6')*read(a);Rs=iv.sqrt(1-Rc**2);Rw=read(z)
 for j in (-1,1):
  ca=precontract({p:pv,r:(Rc,j*Rs,0,0),q:w,x:x_anchor})
  N,D=solve(ca,full); n,d=solve(ca,cap)
  NN=N-t*n;DD=D-t*d
  totalN+=Rw/2*NN;totalD+=Rw/2*DD
  v.append(dict(r=i,sign=j,N=N._mpi_,D=D._mpi_,capN=n._mpi_,capD=d._mpi_))
  print('weighted anchored complement',i,j,NN,DD,flush=True)
  OUT.with_suffix('.partial.json').write_text(json.dumps(v)+'\n')
# This is only a p radial exact NUMERATOR economy. p is sourced at p*
# under odd SU2 parity, but denominator is not eligible for same one-node.
g=read(PP['multiplier'])
print('TOTAL exact positive/signed radial p/r numerator and anchor-only (NOT p-integrated) D',g*totalN,totalD,flush=True)
OUT.write_text(json.dumps(dict(scope='m0 x native degree5 sphere node at middle x radial; same original Q complement and r radial; F at pstar ONLY, p numerator prefactor can be applied to azimuth-integrated orbit but not one atom; D at pstar',N=(g*totalN)._mpi_,D_at_pstar=totalD._mpi_,receipts=v,xradial=xi,xaz=az,angular_rule='axis/cube',rank='precontracted24 + literal8'),indent=2)+'\n')
