"""N6 original unit test; one batch only, no MCMC or saved solver factors."""
import argparse,hashlib,json,os,platform,sys,time
from pathlib import Path
import numpy as np,scipy
from scipy.linalg.lapack import get_lapack_funcs
import ward_sample as w
from wilson_gauge import geometry,initial,curvature
HERE=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def cjson(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def t_hash(x,order='C'):
    h=hashlib.sha256(cjson(dict(shape=list(x.shape),dtype=x.dtype.str,order=order))+b'\0')
    h.update(memoryview(np.ravel(x,order=order)).cast('B'))
    return h.hexdigest()
ref=(HERE/'e07_d4_fixture.py').read_text()
assert sha(ref.encode())=='0b2886d3d087f32d71ec53ef0bd7aabe98cee3790ab409f91bb73b30ac3fd79d'
exec(compile(ref.rsplit('\nreplay_translate()',1)[0],str(HERE/'e07_d4_fixture.py'),'exec'))
def sparse_rhs(walk,rot,even,origins,q):
    label={int(x):i for i,x in enumerate(even)}
    R=np.zeros((12*len(even),12*len(origins)),complex,order='F')
    I3=np.eye(3)
    for j,site in enumerate(origins):
        cols=slice(12*j,12*j+12)
        if site in label:
            k=12*label[site];R[k:k+12,cols]=q*np.kron(w.G5,I3)
        else:
            for d,P in enumerate(w.PROJECTORS):
                x=int(walk[d^1,site]); assert walk[d,x]==site and x in label
                k=12*label[x]; R[k:k+12,cols]+=np.kron(w.G5@P,rot[d,x])
    return R
def streamed_hop(p,indices,walk,rot):
    z=np.zeros((len(indices),)+p.shape[1:],complex)
    for d,P in enumerate(w.PROJECTORS):
        z-=np.einsum('st,xij,xtjb->xsib',P,rot[d,indices],p[walk[d,indices]],optimize=True)
    return z
def s_chunks(ix,size=64):
    for start in range(0,len(ix),size):yield ix[start:start+size]
def reconstruct_and_check(x,origin,even,odd,walk,rot,q):
    N=walk.shape[1]; p=np.zeros((N,4,3,12),complex)
    p[even]=x.reshape(len(even),4,3,12)
    I=np.eye(12).reshape(4,3,12)
    for ix in s_chunks(odd):
        p[ix]=-streamed_hop(p,ix,walk,rot)/q
        match=np.flatnonzero(ix==origin)
        if len(match):p[ix[match[0]]]+=I/q
    squares=np.zeros(12)
    for ix in s_chunks(np.arange(N)):
        e=q*p[ix]+streamed_hop(p,ix,walk,rot)
        match=np.flatnonzero(ix==origin)
        if len(match):e[match[0]]-=I
        squares+=np.einsum('xsib,xsib->b',e.conj(),e).real
    residual=float(np.sqrt(squares.max()));assert residual<1e-8
    return p,residual
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--batch',type=int,choices=range(12),default=0)
    args=parser.parse_args()
    t=time.perf_counter(); stage={}
    tick=lambda name,start:stage.update({name:time.perf_counter()-start})
    geo=geometry(6); m=-1/2592;q=4+m
    U=initial(6,np.random.default_rng(173),True)
    allorig=np.flatnonzero(geo[0][:,0]==0).tolist()
    parts=[allorig[i:i+18] for i in range(0,216,18)]
    origins=parts[args.batch]; assert len(parts)==12 and len(origins)==18
    k={'schema':'E07-D4-sparse-batch-v1','field':t_hash(np.ascontiguousarray(U,dtype='<f8')),
       'source_sha256':sha(Path(__file__).read_bytes()),'ref_sha256':sha(ref.encode()),
       'pins':[sha((HERE/f).read_bytes()) for f in ('ward_sample.py','wilson_gauge.py','hermitian.py')],
       'mass':'-1/2592','beta':'not applicable fixed U','side':6,'spin':'AP time',
       'source_time':0,'sink_time':2,'partition':parts,'basis':'J1,J2 E,B,F C,Cgamma0',
       'backend':[platform.machine(),platform.python_version(),np.__version__,scipy.__version__],
       'thread_env':{x:os.environ.get(x) for x in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS')}}
    walk,rot=w.shifts(U,geo); h,even=w.form(geo,walk,rot,m)
    odd=np.setdiff1d(np.arange(len(U)),even)
    tick('form',t)
    t1=time.perf_counter(); rhs=sparse_rhs(walk,rot,even,origins,q)
    # Cross-check one even and one odd column group only, not a full batch B.
    for parity in (0,1):
        j=next((j for j,o in enumerate(origins) if geo[0][o].sum()%2==parity),None)
        if j is None: continue
        pilot=np.zeros((len(U),4,3,12),complex);pilot[origins[j]]=np.eye(12).reshape(4,3,12)
        direct=np.einsum('st,xtib->xsib',w.G5,(q*pilot-w.hop(pilot,walk,rot))[even]).reshape(-1,12)
        np.testing.assert_array_equal(rhs[:,12*j:12*j+12],direct)
        del pilot,direct
    rhs_hash=t_hash(rhs,'F'); h_hash=t_hash(h,'F')
    tick('sparse_rhs_and_input_hash',t1)
    t1=time.perf_counter()
    trf,trs=get_lapack_funcs(('hetrf','hetrs'),(h,))
    fact,piv,info=trf(h,lower=1,overwrite_a=1,lwork=64*len(h));assert info==0
    in_place=bool(np.shares_memory(h,fact)); del h
    tick('hetrf',t1); t1=time.perf_counter()
    x,info=trs(fact,piv,rhs,lower=1,overwrite_b=1); assert info==0
    rhs_in_place=bool(np.shares_memory(rhs,x)); del rhs
    tick('hetrs',t1); t1=time.perf_counter()
    neg=0; logabs=0; j=0
    while j<len(piv):
        if piv[j]>0:v=[fact[j,j].real];j+=1
        else:
            assert j+1<len(piv) and piv[j]==piv[j+1]
            a,b,c=fact[j,j].real,fact[j+1,j+1].real,fact[j+1,j]
            large=(a+b)/2+np.copysign(np.hypot((a-b)/2,abs(c)),a+b)
            v=[large,(a*b-abs(c)**2)/large];j+=2
        assert all(z!=0 and np.isfinite(z) for z in v)
        neg+=sum(z<0 for z in v); logabs+=sum(np.log(abs(z)) for z in v)
    offset=neg-6*len(even);assert offset%2==0
    fact_hash=t_hash(fact,'F'); piv_hash=t_hash(piv); del fact,piv
    tick('inertia_and_factor_hash',t1);t1=time.perf_counter()
    field,_=curvature(U,geo);req,cache=canonical_temporal(geo,walk,rot,w.adjoint(U),field,(2,))
    rows=[]
    for j,o in enumerate(origins):
        p,err=reconstruct_and_check(x[:,12*j:12*j+12],o,even,odd,walk,rot,q)
        J,D=cached_one(field,p,o,req,cache)
        vals=np.asarray([J[s] for s in (1,2)])
        assert np.max(abs(vals.imag))<1e-10
        marks=dict(J=vals.real.tolist(),D4=(-D[2]).real.tolist())
        rows.append(dict(origin=o,residual=err,marks=marks,marks_sha256=sha(cjson(marks))))
        del p
    tick('stream_reconstruct_residual_and_marks',t1)
    pk=sha(cjson(k))
    payload=dict(partition_key=pk,identity=k,batch=args.batch,origins=origins,
                 rhs_columns=x.shape[1],rhs_sha256=rhs_hash,h_sha256=h_hash,
                 factor_sha256=fact_hash,pivots_sha256=piv_hash,
                 pf_sign=int((-1)**(offset//2)),log_abs_pf=float(logabs/2),rows=rows,
                 stages_seconds=stage,total_seconds=time.perf_counter()-t,
                 factor_in_place=in_place,rhs_in_place=rhs_in_place,
                 measured=True,simulated=False,
                 resource={'h_bytes':967458816,'rhs_bytes':x.nbytes,
                           'per_origin_p_bytes':len(U)*4*3*12*16,
                           'residual_tile_bytes':64*4*3*12*16,
                           'rhs_batch_origins':18,'max_residual':max(y['residual'] for y in rows)})
    payload['batch_key']=sha(cjson([pk,args.batch,origins,rhs_hash]))
    print(json.dumps(payload,indent=2,sort_keys=True))
if __name__=='__main__':main()

