import argparse,datetime,hashlib,io,json,sys,time,types
from pathlib import Path
import numpy as np
sha=lambda b:hashlib.sha256(b).hexdigest()
ap=argparse.ArgumentParser()
for path in ('field','geometry-helper','runtime-dir','all-time-receipt'):
    ap.add_argument('--'+path,type=Path,required=True)
args=ap.parse_args()
def pinned(p,h):
    b=p.read_bytes()
    if sha(b)!=h:raise ValueError('input SHA256 mismatch: '+str(p))
    return b
meta={
 'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
 'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
 'ward_sample.py':'f2e280528d70b8883e6ce398d67da4e0851f2bb990fd465731e786b6a12cbc66',
}
src={k:pinned(args.runtime_dir/k,v) for k,v in meta.items()}
h=pinned(args.geometry_helper,'0b2886d3d087f32d71ec53ef0bd7aabe98cee3790ab409f91bb73b30ac3fd79d')
field=pinned(args.field,'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049')
arch=pinned(args.all_time_receipt,'a58cda21a77291c045463e319d055757c3bf6a2ec376d4993cd8bd7924019a67')
for name,bs in src.items():
    mod=name.removesuffix('.py')
    m=types.ModuleType(mod);m.__file__=str(args.runtime_dir/name)
    if mod in sys.modules:raise ValueError('module name already loaded: '+mod)
    sys.modules[mod]=m
    exec(compile(bs,m.__file__,'exec'),m.__dict__)
from wilson_gauge import geometry,curvature,adjoint,inv,PLANES
import ward_sample as w

S = 1j * (w.G5 @ w.GAMMA[0])
Si = S
C = w.GAMMA[0] @ w.GAMMA[2]
assert np.array_equal(S.T@C@S,C)
assert np.array_equal(S.T@C@w.GAMMA[0]@S,-C@w.GAMMA[0])
assert np.array_equal(S@w.GAMMA[0]@Si,-w.GAMMA[0])
assert all(np.array_equal(S@G@Si,G) for G in w.GAMMA[1:])
sha=lambda b:hashlib.sha256(b).hexdigest()
utc=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ts=utc(); start=time.monotonic()
assert sha(h)=='0b2886d3d087f32d71ec53ef0bd7aabe98cee3790ab409f91bb73b30ac3fd79d'
env={}; exec(compile(h.decode().split(chr(10)+'replay_translate()')[0],str(args.geometry_helper),'exec'),env)
U=np.load(io.BytesIO(field),allow_pickle=False); np.testing.assert_equal(U.shape,(1296,4,4))
u_hash=sha(np.ascontiguousarray(U,dtype='<f8').tobytes())
assert u_hash=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
g=geometry(6); t=g[0][:,0]; n=6
cd={tuple(x):i for i,x in enumerate(g[0])}
perm=np.array([cd[(-x[0]%n,*x[1:])] for x in g[0]])
Ur=U[perm].copy(); Ur[:,0]=inv(U[g[2][perm,0],0])
np.testing.assert_array_equal(Ur[perm,1:],U[:,1:])
geoerr=np.max(abs(inv(Ur[g[2][perm,0],0])-U[:,0]))
assert geoerr<1e-16
F,act=curvature(U,g); Fr,ar=curvature(Ur,g)
par=np.array([-1 if mu==0 else 1 for mu,nu in PLANES])
ef=float(np.max(abs(Fr-F[perm]*par[None,:,None]))); assert ef<1e-13 and abs(ar-act)<1e-12
walk,rot=w.shifts(U,g); wr,rr=w.shifts(Ur,g)
sg=np.where(t==0,1,-1)
# Algebraic D_ref R= R D on a deterministic trial spinor, not a new solve.
rng=np.random.default_rng(777)
r=(rng.normal(size=(len(U),4,3,2))+1j*rng.normal(size=(len(U),4,3,2)))
def R(x):return sg[:,None,None,None]*np.einsum('ab,xbic->xaic',S,x[perm])
hoperr=float(np.max(abs(w.hop(R(r),wr,rr)-R(w.hop(r,walk,rot)))))
assert hoperr<1e-12
# Independent projected-linear contraction using a trial full site-0 column.
# Physical rows below use saved archive output plus the proven covariance, not this trial.
p=rng.normal(size=(len(U),4,3,4,3))+1j*rng.normal(size=(len(U),4,3,4,3))
pr=sg[:,None,None,None,None]*np.einsum('ab,xbicj,cd->xaidj',S,p[perm],Si)
req,c0=env['canonical_temporal'](g,walk,rot,adjoint(U),F,tuple(range(n)))
reqr,cr=env['canonical_temporal'](g,wr,rr,adjoint(Ur),Fr,tuple(range(n)))
j,_=env['cached_one'](F,p,0,req,c0); jr,_=env['cached_one'](Fr,pr,0,reqr,cr)
j=np.asarray([j[k] for k in range(n)]); jr=np.asarray([jr[k] for k in range(n)])
refl=np.asarray([1,-1])
proj=float(np.max(abs(jr-j[::-1]*refl))); assert proj<1e-12
wrong=float(np.max(abs(jr+j[::-1]*refl))); assert wrong>1e-5
old=json.loads(arch);assert old['inputs']['field_raw_sha256']==u_hash
oldJ=np.asarray(old['J']); arch_partner=oldJ[::-1]*refl
print(json.dumps(dict(status='PASS',start=ts,end=utc(),elapsed_s=time.monotonic()-start,
    field_raw_sha256=u_hash,reflected_field_raw_sha256=sha(np.ascontiguousarray(Ur,dtype='<f8').tobytes()),
    source_receipt_sha256=sha(arch),clover_covariance_max=ef,signed_hop_covariance_max=hoperr,
    original_literal_wilson_price_delta=float(ar-act),trial_projected_pin_max=proj,wrong_no_AP_sign_delta=wrong,
    reflected_archived_J_against_B=arch_partner[:,1,:].tolist(),new_solves=0,
    limits='same field deterministic partner only; archived source B projected with J, no B–B or independent trace evidence'),indent=2))

