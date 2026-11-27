import argparse,datetime,hashlib,json,subprocess,sys,time,types
from pathlib import Path
import numpy as np
from matvec import WilsonMatvec, original_su2_adjoint
p=argparse.ArgumentParser();p.add_argument('--native-dir',required=True,type=Path); a=p.parse_args()
pins={'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
      'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
      'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
sha=lambda x:hashlib.sha256(x).hexdigest()
for f,h in pins.items():
    b=(a.native_dir/f).read_bytes();assert sha(b)==h
    k=f.removesuffix('.py'); assert k not in sys.modules
    m=types.ModuleType(k);m.__file__=str(a.native_dir/f);sys.modules[k]=m
    exec(compile(b,m.__file__,'exec'),m.__dict__)
import ward_sample as w, wilson_gauge as g
t0=time.monotonic(); utc=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat(); ts=utc()
N=4; G=g.geometry(N); V=N**4; dim=12*V
seed=73; U=g.initial(N,np.random.default_rng(seed),True)
q=4-1/5184
walk,rot=w.shifts(U,G)
radj=float(np.max(abs(original_su2_adjoint(U)-g.adjoint(U)))); assert radj<2e-15
inds=np.arange(dim).reshape(V,12)
# Independent explicit assembly: original forward/backward signed rotations and full 12x12 blocks.
D=np.eye(dim,dtype=np.complex128)*q
for P,W,R in zip(w.PROJECTORS,walk,rot):
    k=np.einsum('ab,xij->xaibj',P,R).reshape(V,12,12)
    D[inds[:,:,None],inds[W][:,None,:]]-=k
T=WilsonMatvec(U,N,w.PROJECTORS,w.G5,tile=47)
rng=np.random.default_rng(9001)
x=(rng.normal(size=(V,4,3,12))+1j*rng.normal(size=(V,4,3,12)))
direct=np.einsum('ab,bk->ak',D,x.reshape(dim,12)).reshape(x.shape)
y=T(q,x)
errors={'matrix_free_vs_original_dense_max':float(np.max(abs(y-direct))), 'matrix_free_vs_native_hop_max':float(np.max(abs(y-(q*x+w.hop(x,walk,rot)))))}
yre=np.einsum('ba,bk->ak',D.conj(),x.reshape(dim,12)).reshape(x.shape)
errors['adjoint_vs_original_dense_max']=float(np.max(abs(T.adjoint(q,x)-yre)))
# AP negative control must change the temporal boundary rows and no other rows.
bad=WilsonMatvec(U,N,w.PROJECTORS,w.G5,ap_time=False,tile=47)(q,x)
boundary=np.isin(G[0][:,0],(0,N-1))
errors['periodic_wrong_boundary_max']=float(np.max(abs(bad[boundary]-y[boundary])))
errors['periodic_nonboundary_max']=float(np.max(abs(bad[~boundary]-y[~boundary])))
assert max(errors[k] for k in ('matrix_free_vs_original_dense_max','matrix_free_vs_native_hop_max','adjoint_vs_original_dense_max'))<1e-12
assert errors['periodic_wrong_boundary_max']>1 and errors['periodic_nonboundary_max']==0
# No solve: apply native even Hermitian Schur to a test block with odd baseline zero.
h,e=w.form(G,walk,rot,q-4)
y0=np.zeros_like(x);y0[e]=x[e]
h2=T(0.,T(0.,y0))
ym=np.einsum('ab,xbik->xaik',w.G5,q*q*x[e]-h2[e]).reshape(len(h),12)
sd=np.einsum('ab,bk->ak',h,x[e].reshape(len(h),12))
errors['even_schur_action_max']=float(np.max(abs(ym-sd)))
assert errors['even_schur_action_max']<1e-12
print(json.dumps(dict(status='PASS',start_utc=ts,end_utc=utc(),elapsed_s=time.monotonic()-t0,
    scope='deterministic N4 generated gauge trial; no solve or Pf sign',N=N,native_sources_sha256=pins,
    raw_field_sha256=sha(np.ascontiguousarray(U,dtype='<f8').tobytes()),mass='-1/5184',seed=seed,RHS=12,
    tile=47,rotations_match=radj,errors=errors),indent=2))

