import hashlib,json,platform,sys,os
from pathlib import Path
import numpy as np, scipy
from scipy.linalg.lapack import get_lapack_funcs
import ward_sample as w
from wilson_gauge import geometry, initial, curvature
THIS=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def canonical_json(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def data_hash(x,order='C'):
    y=np.ravel(x,order=order)
    return sha(memoryview(y).cast('B'))
def typed_hash(x,order='C'):
    return sha(canonical_json({'shape':list(x.shape),'dtype':x.dtype.str,'order':order})+bytes.fromhex(data_hash(x,order)))
defs=(THIS/'e07_d4_fixture.py').read_text()
assert sha(defs.encode())=='0b2886d3d087f32d71ec53ef0bd7aabe98cee3790ab409f91bb73b30ac3fd79d'
exec(compile(defs.rsplit('\nreplay_translate()',1)[0],str(THIS/'e07_d4_fixture.py'),'exec'))
n=6;m=-1/2592;geo=geometry(n);U=initial(n,np.random.default_rng(173),True)
groups=((0,21),(36,111)); origins=tuple(x for g in groups for x in g)
assert len(origins)==len(set(origins))==4
walk,rot=w.shifts(U,geo); h,even=w.form(geo,walk,rot,m)
odd=np.ones(len(U),bool);odd[even]=False
q=4+m; nr=12*len(origins); assert nr==48 and not 2592==nr
B=np.zeros((len(U),4,3,nr),complex)
for i,x in enumerate(origins): B[x,:,:,12*i:12*i+12]=np.eye(12).reshape(4,3,12)
rhs=np.asfortranarray(np.einsum('st,xtib->xsib',w.G5,(q*B-w.hop(B,walk,rot))[even]).reshape(-1,nr))
assert h.flags.f_contiguous and rhs.flags.f_contiguous
pre_h_hash=typed_hash(h,'F')
trf,trs=get_lapack_funcs(('hetrf','hetrs'),(h,))
factor,piv,info=trf(h,lower=1,overwrite_a=1,lwork=64*len(h)); assert info==0
factor_hash=typed_hash(factor,'F'); piv_hash=typed_hash(piv)
batches=[(slice(24*i,24*(i+1)),list(g)) for i,g in enumerate(groups)]
x_fused,info=trs(factor,piv,rhs.copy(order='F'),lower=1,overwrite_b=1); assert info==0
ys=[]; group_receipt=[]
for ss,g in batches:
    y,info=trs(factor,piv,rhs[:,ss].copy(order='F'),lower=1,overwrite_b=1);assert info==0
    ys.append(y)
    group_receipt.append({'origins':g,'columns':[ss.start,ss.stop],'rhs_sha256':typed_hash(rhs[:,ss],'F'),'solution_sha256':typed_hash(y,'F')})
x_sep=np.asfortranarray(np.column_stack(ys))
assert typed_hash(factor,'F')==factor_hash and typed_hash(piv)==piv_hash
field,_=curvature(U,geo);req,cache=canonical_temporal(geo,walk,rot,w.adjoint(U),field,(2,))
def extract(x):
    P=np.zeros_like(B);P[even]=x.reshape(-1,4,3,nr);P[odd]=(B-w.hop(P,walk,rot))[odd]/q
    R=(q*P+w.hop(P,walk,rot)-B).reshape(-1,nr)
    err=float(np.max(np.linalg.norm(R,axis=0)));assert err<1e-8
    Js=[]
    for i,o in enumerate(origins):
        J,D=cached_one(field,P[:,:,:,12*i:12*(i+1)],o,req,cache)
        Js.append(np.asarray([J[1],J[2],-D[2]]))
    return err,np.asarray(Js)
rf,jf=extract(x_fused);rs,js=extract(x_sep)
np.testing.assert_allclose(x_fused,x_sep,atol=2e-11,rtol=1e-10)
np.testing.assert_allclose(jf,js,atol=2e-11,rtol=1e-10)
key={'field':typed_hash(np.ascontiguousarray(U,dtype='<f8')),'mass':'-1/2592','side':6,'spin':'AP time','source_time':0,'sink_time':2,'protocol_file':sha((THIS/'restart_contract.json').read_bytes()),'origins':list(origins),'hetrf_lower':1,'solver':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'machine':platform.machine(),'threads':2},'input_h':pre_h_hash,'factor':factor_hash,'pivots':piv_hash}
for g in group_receipt:g['run_key']=sha(canonical_json(key))
report={'factorizations':1,'hetrs_calls':3,'nrhs_fused':nr,'nrhs_groups':[24,24],'run_key':sha(canonical_json(key)),'identity':key,'groups':group_receipt,'byte_equal_solution':typed_hash(x_fused,'F')==typed_hash(x_sep,'F'),'byte_equal_marks':typed_hash(jf)==typed_hash(js),'solution_fused_sha256':typed_hash(x_fused,'F'),'solution_separate_sha256':typed_hash(x_sep,'F'),'marks_fused_sha256':typed_hash(jf),'marks_separate_sha256':typed_hash(js),'max_solution_diff':float(np.max(abs(x_fused-x_sep))),'max_marks_diff':float(np.max(abs(jf-js))),'residual_fused':rf,'residual_separate':rs,'factor_pivots_unchanged':True}
print(json.dumps(report,indent=2,sort_keys=True))

