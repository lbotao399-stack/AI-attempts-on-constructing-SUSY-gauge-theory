"""Independent literal 12-index Wick contraction and archive checks."""
import numpy as np,json,zipfile
import bridge as B,anomaly_readers as A
from geodesic_944872 import setup
z=np.load('larger_944872.npz',allow_pickle=False);g=B.Geometry(tuple(map(int,z['shape'])));u,_=setup(*z['U']);v,_=setup(*z['Vaux'])
def C(x):return np.asarray(x['real'])+1j*np.asarray(x['imag'])
G5=np.diag([1,1,-1,-1]);Pp=(np.eye(4)+G5)/2;Pm=(np.eye(4)-G5)/2
ax=[np.kron(-A.CI@t@G5,np.eye(3)) for t in B.G];Bp=np.kron(-A.CI@Pp,np.eye(3));Bm=np.kron(-A.CI@Pm,np.eye(3))
for line in open('geodesic_944872.jsonl'):
 d=json.loads(line)
 if d['event']!='point':continue
 s=d['s'];path=f'geodesic_944872_{s:.2f}.npz'
 with zipfile.ZipFile(path) as f:assert f.testzip() is None
 with np.load(path,allow_pickle=False) as x:
  assert all(x[k].dtype.kind!='O' for k in x.files)
  assert np.array_equal(x['U'],u(s)) and np.array_equal(x['Vaux'],v(s))
  assert x['index']==0 and min(x['Aev'])==d['min_A'] and x['Hgap']==d['Hgap']
  assert x['Aev'].size==g.n and min(x['Aev'])>0
  p=g.all_faces(x['U']);assert np.all(np.isfinite([B.logplaquette(a,b,6.) for a,b in zip(p,x['Vaux'])]))
 errors=[]
 for profile in d['data']['profiles']:
  q=profile['protected'];M=C(q['centered_cross_block'])
  def K(a,b):return -.5*np.einsum('ij,kl,ik,jl->',a,b,M,M,optimize=True)
  aa=sum(K(a,a) for a in ax);ms=(K(Bp,Bm)+K(Bm,Bp))/2
  local=np.dot(C(q['axial_singleton_x']),C(q['axial_singleton_y']))
  fc=aa+4*ms;ff=fc+local
  errors.append([abs(aa-C(q['canonical_AA_cross'])),abs(ms-C(q['M_sym'])),abs(fc-C(q['Fcross'])),abs(ff-C(q['Ffull']))])
 print(json.dumps(dict(s=s,archive='PASS',direct_Wick_max=np.max(errors,axis=0).tolist())))
