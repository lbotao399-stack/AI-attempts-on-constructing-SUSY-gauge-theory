
import hashlib,json,platform,pathlib,sys
import numpy as np
import scipy
from wilson_gauge import initial,geometry
p=pathlib.Path(__file__).parent
def digest(x):return hashlib.sha256(x).hexdigest()
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def field_hash(u):
    a=np.ascontiguousarray(u,dtype='<f8')
    return digest(canon({'dtype':a.dtype.str,'shape':list(a.shape),'axes':'site[time,x,y,z],positive_axis[time,x,y,z],quaternion[w,x,y,z]'})+b'\0'+a.tobytes())
geom=geometry(6)[0]
idx={tuple(x):i for i,x in enumerate(geom)}
U=initial(6,np.random.default_rng(173),True)
P=[idx[tuple((x+np.array([0,1,0,0]))%6)] for x in geom]
def key(u, batches):
    return dict(protocol_sha256=digest((p/'restart_contract.json').read_bytes()),fixture_sha256=digest((p/'e07_d4_fixture.py').read_bytes()),field_identity=field_hash(u),side=6,spin_boundary='AP time',mass_exact='-1/2592',beta_exact='not applicable fixed U fixture',source_time=0,sink_time=2,raw_basis='J1,J2 E,B,F C,Cgamma0',ordered_origin_batches=batches,backend={'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'machine':platform.machine()})
a,b=key(U,[[0],[36]]),key(U[P],[[0]]); assert a['field_identity']!=b['field_identity']
print('FIXED_U_KEY',digest(canon(a)), 'TRANSLATED_U_KEY',digest(canon(b)))
print('FIXED_U_FIELDS',json.dumps(a,sort_keys=True))
print('TRANSLATED_U_FIELD',b['field_identity'])

