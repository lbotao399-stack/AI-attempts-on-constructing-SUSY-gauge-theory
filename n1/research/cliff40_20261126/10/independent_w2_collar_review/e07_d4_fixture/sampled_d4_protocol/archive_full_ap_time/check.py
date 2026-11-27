import argparse,datetime,gzip,hashlib,io,json,sys,time,types,zlib
from fractions import Fraction
from pathlib import Path
import numpy as np

PINS={
 'geometry_helper':'0b2886d3d087f32d71ec53ef0bd7aabe98cee3790ab409f91bb73b30ac3fd79d',
 'original_ward':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
 'ward_sample.py':'f2e280528d70b8883e6ce398d67da4e0851f2bb990fd465731e786b6a12cbc66',
 'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
 'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
 'archive':'d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806',
 'field':'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049',
 'previous_receipt':'ad1bd19de96f144d4741f092c97250b465ad9ba8c1b38ac9e78e99ba19be4d41',
}
def sha(b):return hashlib.sha256(b).hexdigest()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
t=time.monotonic(); start=utc()
ap=argparse.ArgumentParser()
for name in ('geometry-helper','original-ward','runtime-dir','archive','field','previous-receipt'):
    ap.add_argument('--'+name,required=True,type=Path)
args=ap.parse_args()

def read_pin(name,path):
    b=path.read_bytes()
    if sha(b)!=PINS[name]:
        raise ValueError('pinned SHA256 mismatch for '+name)
    return b
pinned={key:read_pin(key,getattr(args,key)) for key in
        ('geometry_helper','original_ward','archive','field','previous_receipt')}
for key in ('hermitian.py','wilson_gauge.py','ward_sample.py'):
    pinned[key]=read_pin(key,args.runtime_dir/key)

# Execute exactly verified Python bytes in dependency order, ignoring local pycache.
def verified_module(key):
    name=key.removesuffix('.py')
    if name in sys.modules:raise RuntimeError('module already loaded before pinned check: '+name)
    m=types.ModuleType(name)
    m.__file__=str(args.runtime_dir/key); sys.modules[name]=m
    exec(compile(pinned[key],m.__file__,'exec'),m.__dict__)
    return m
verified_module('hermitian.py')
gauge=verified_module('wilson_gauge.py')
w=verified_module('ward_sample.py')
adjoint,curvature,geometry=gauge.adjoint,gauge.curvature,gauge.geometry
s=pinned['geometry_helper'].decode()
needle=chr(10)+'replay_translate()'

assert s.count(needle)==1
env={}
exec(compile(s.split(needle)[0],str(args.geometry_helper),'exec'),env)

rows=[]
for line in gzip.decompress(pinned['archive']).splitlines():
    b,crc=line.rsplit(b' ',1)
    if zlib.crc32(b)!=int(crc):raise ValueError('original archive CRC mismatch')
    r=json.loads(b)
    if r['kind']=='start' and r['seed']==700050:rows.append((r,b))
assert len(rows)==1
r,raw=rows[0]
assert sha(raw)=='b298c636982ec0a87243907de82c29f6159afb01d7974e3ee58bf7ece8348c41'
assert tuple(r.get('source_sites',[0]))==(0,)
arch=r['base']; assert arch['sign']==1
g=geometry(6); N=6
U=np.load(io.BytesIO(pinned['field']),allow_pickle=False)
assert U.shape==(6**4,4,4) and np.isfinite(U).all()
u_hash=sha(np.ascontiguousarray(U,dtype='<f8').tobytes())
assert u_hash=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
legacy=json.loads(pinned['previous_receipt'])
assert legacy['field_raw_sha256']==u_hash and legacy['anchor']['origins']==[0]
lr=next(x for x in legacy['marks'] if x['m']=='-1/5184')

walk,rot=w.shifts(U,g)
F,_=curvature(U,g)
req,cache=env['canonical_temporal'](g,walk,rot,adjoint(U),F,tuple(range(N)))
work={}
def hook(u,F0,p,origin):
    assert u is U and origin==0
    np.testing.assert_array_equal(F0,F)
    J,R=env['cached_one'](F,p,origin,req,cache)
    work['J']=np.asarray([J[k] for k in range(N)])
    work['D']=np.asarray([-R[k] for k in range(N)])
    work['direct']=np.asarray([-env['direct_CW8'](F,p,g,walk,rot,origin,U,k) for k in range(N)])
    # Return only the old packet's times to avoid altering its measurement protocol.
    return work['J'][[1,2]].real
rec=w.measure(U,g,float(Fraction(-1,5184)),(0,),d4_hook=hook)
assert rec['sign']==lr['pf_sign']==1
chan=np.max(abs(np.asarray(rec['channels'])-lr['channels']))
archdiff=float(np.max(abs(np.asarray(rec['channels'])-arch['channels'])))
assert archdiff<1e-10 and abs(rec['log_abs_pf']-arch['log_abs_pf'])<1e-7
assert chan<1e-10 and abs(rec['log_abs_pf']-lr['log_abs_pf'])<1e-7
J,D,direct=(work[x] for x in ('J','D','direct'))
assert np.max(abs(J.imag))<1e-13 and np.max(abs(D.imag))<1e-13
J,D,direct=J.real,D.real,direct.real
diff=float(np.max(abs(D-direct))); assert diff<1e-12
assert np.max(abs(J[[1,2]]-np.asarray(lr['raw_links'])))<1e-12
assert np.max(abs(D[2]-np.asarray(lr['raw_D4'])))<1e-12
np.testing.assert_allclose(D.sum(axis=0),-J[-1],atol=1e-14)
tests=[]
for name,eta in [('seam_test',(2,1,0,-1,-2,-1)),('away_from_source',(0,0,1,2,1,0))]:
    eta=np.asarray(eta); ap_forward=np.roll(eta,-1); ap_forward[-1]*=-1
    L=np.einsum('t,tcp->cp',eta,D); R=np.einsum('t,tcp->cp',ap_forward-eta,J)/2
    err=float(np.max(abs(L-R))); assert err<1e-14
    wrong=np.einsum('t,tcp->cp',np.roll(eta,-1)-eta,J)/2
    np.testing.assert_allclose(wrong-L,eta[0]*J[-1],atol=1e-14)
    if eta[0]:assert np.max(abs(wrong-L))>1e-5
    tests.append(dict(name=name,eta=eta.tolist(),correct_max=err,periodic_wrong_max=float(np.max(abs(wrong-L))),
        raw_smeared_D4=L.tolist()))
print(json.dumps(dict(status='PASS',start=start,end=utc(),elapsed_s=time.monotonic()-t,
    inputs=dict(seed=700050,original_archive_mass='-1/5184',origins=[0],field_raw_sha256=u_hash,
        legacy_same_field_receipt_sha256=PINS['previous_receipt'],
        cache_fixture_sha256=PINS['geometry_helper'], archive_row_sha256=sha(raw), input_sha256=PINS),
    Pf_sign=rec['sign'],source_residual=rec['source_residual'],legacy_max_diff=float(chan),archived_center_diff=archdiff,
    all_time_direct_CW8_max_delta=diff,ap_wrap_J=J[-1].tolist(),J=J.tolist(),D4=D.tolist(),summation_by_parts=tests,
    scope='one original source and mass, all 6 temporal sink base cuts, no ensemble, no dimensionful go/no-go'),indent=2))

