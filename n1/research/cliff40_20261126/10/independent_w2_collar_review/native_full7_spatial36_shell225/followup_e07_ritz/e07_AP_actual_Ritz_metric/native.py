import sys, json, hashlib, runpy, contextlib, io
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from scipy.special import iv
base=Path(__file__).resolve().parent.parent
src=base/'e07_AP_actual_center_gaussian_gram/check.py'
sect=base/'e07_AP_actual_clover_center_sectors/check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='09701db8fdb62378e088251813b7ae948fe3f3d052e02dbc7d51179b2964d354'
hs='7baed7503142b7dfd55cd11777357ad70e1354b21f41d0d8df6b6f77daac5f53'
assert hashlib.sha256(sect.read_bytes()).hexdigest()==hs
if len(sys.argv)>1:
 p=Path(sys.argv[1])
 assert hashlib.sha256(p.read_bytes()).hexdigest()=='39c786e4a30b070afc7ceec50d6d2733ff6dc32d8f72df62d7bbc7c73c8689ec'
 U_archive=np.load(p,allow_pickle=False);assert U_archive.shape==(1296,4,4)
 pre=sect.read_text()
 lo=pre.index('n=len(coords)');hi=pre.index('nslots=len(edges)+1')
 pre=pre[:lo]+'U=U_archive.copy()\n'+pre[hi:]
 original=runpy.run_path
 def mapped(p,*a,**kw):
  if Path(p)!=sect:return original(p,*a,**kw)
  M={'__file__':str(sect),'__name__':'__main__','U_archive':U_archive}
  exec(compile(pre,str(sect),'exec'),M)
  return M
 runpy.run_path=mapped
 label=p.name
else:label='original deterministic nonflat native deck'
sys.argv=[str(src),hs]
with contextlib.redirect_stdout(io.StringIO()):g=runpy.run_path(str(src))
from wilson_gauge import walk,PLANES
d=g['d'];U=d['U'];ids=d['ids'];fw,bw=d['fw'],d['bw']
q1,q2=iv(2,8)/iv(1,8),iv(3,8)/iv(1,8)
D00=486/q1**4
Dpp=.5/q2**4+635*.75/q1**8+12*(F(3,16)+F(9,16)/q2)/q1**6
leaf=walk(U,fw,bw,ids[:1],[(1,1),(2,1),(1,-1),(2,-1)])[0]
w=0.
for a,b in PLANES[3:]:
  ur=walk(U,fw,bw,ids,[(a,1),(b,1),(a,-1),(b,-1)])
  w += np.sum(1-ur[:,0])
f=g['phis'].sum(axis=1);z=g['V'].sum(axis=1)
A=486*np.vdot(f,z).real;assert A>0
chi=2*leaf[0]
ll=float(-8*w+g['f00log']+np.log(A))
D=np.diag([D00,Dpp]);v=np.array([1,chi]);J=np.outer(v/np.sqrt(np.diag(D)),v/np.sqrt(np.diag(D)))
print(json.dumps({'frozen_deck':label,'fixed_P_origin_x1_x2_chi1':float(chi),'local_original_BB_slope_coefficient_f_Ainv_f':float(A),'native_F00_log':g['f00log'],'native_log_spatial_vW':float(-8*w),'log_absolute_N00_same_true_integrand':ll,'pointwise_2x2_Ritz_shape_common_native_weight_removed':J.tolist(),'analytic_metric_D00':D00,'analytic_metric_DPP':float(Dpp),'outer_Haar_or_temporal_trace_evaluated':False}))

