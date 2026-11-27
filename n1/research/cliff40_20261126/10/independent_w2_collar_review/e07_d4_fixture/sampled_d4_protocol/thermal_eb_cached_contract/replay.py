import argparse,datetime,hashlib,io,json,sys,time,types
from pathlib import Path
import numpy as np
from contract import contract, reflected_point
p=argparse.ArgumentParser()
for name in ('field','anchors','native-dir','archive-receipt'):
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
utc=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ts=utc(); begin=time.monotonic()
def read(path,expected):
    b=path.read_bytes()
    if sha(b)!=expected:raise ValueError('unexpected input SHA256 '+str(path))
    return b
pins={
 'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
 'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
 'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
 'anchors':'7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9',
 'field':'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049',
 'receipt':'ad1bd19de96f144d4741f092c97250b465ad9ba8c1b38ac9e78e99ba19be4d41',
}
u=np.load(io.BytesIO(read(a.field,pins['field'])),allow_pickle=False)
with np.load(io.BytesIO(read(a.anchors,pins['anchors'])),allow_pickle=False) as ar:
    assert ar.files==['minus','center','plus']
    prop=ar['center']
receipt=json.loads(read(a.archive_receipt,pins['receipt']))
native={k:read(a.native_dir/k,pins[k]) for k in ('hermitian.py','wilson_gauge.py','ward_sample.py')}
for k,b in native.items():
    name=k.removesuffix('.py')
    if name in sys.modules:raise ValueError('unexpected preloaded native: '+name)
    m=types.ModuleType(name);m.__file__=str(a.native_dir/k);sys.modules[name]=m
    exec(compile(b,m.__file__,'exec'),m.__dict__)
g=sys.modules['wilson_gauge'].geometry(6)
res=contract(u,g,prop,native=sys.modules['ward_sample'])
R=reflected_point(res['all_projected'])
np.testing.assert_array_equal(reflected_point(R),res['all_projected'])
m=next(z for z in receipt['marks'] if z['m']=='-1/5184')
old=np.asarray(m['channels'])[:,0]
delta=float(np.max(abs(old-res['legacy_chi_time2'])))
eb_bb=float(np.max(abs(res['EB_source_B'][2]+res['BB_source_B'][2]-old[1])))
assert delta<2e-12 and eb_bb<2e-12
T=res['ordered_wick_spin_tensor']
print(json.dumps(dict(status='PASS',start=ts,end=utc(),elapsed_s=time.monotonic()-begin,input_sha256=pins,
    point_cache_shape=list(prop.shape),point_cache_dtype=str(prop.dtype),point_cache_bytes=prop.nbytes,
    native_source_residual=res['native_source_residual'],legacy_time2_abs_delta=delta,
    EB_plus_BB_vs_legacy_B_source_time2=eb_bb,all_projected_shape=list(res['all_projected'].shape),
    all_projected=res['all_projected'].tolist(),reflected_point_projected=R.tolist(),
    EB_source_B=res['EB_source_B'].tolist(),BB_source_B=res['BB_source_B'].tolist(),
    unprojected_wick_tensor_real=T.real.tolist(),unprojected_wick_tensor_imag=T.imag.tolist(),
    scope='same archived seed U, source and center mass; no factor/solve, no new chain; NOT full coherent-adjoint Gram or continuum'),indent=2))

