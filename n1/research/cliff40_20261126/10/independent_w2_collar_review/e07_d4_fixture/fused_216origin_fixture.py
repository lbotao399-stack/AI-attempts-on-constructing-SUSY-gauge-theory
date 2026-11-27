"""Pinned deterministic E07 RAM-only factor, 12 shaped batches, no sampling."""
import hashlib,json,os,platform,resource,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
earlier=(HERE/'sparse_18origin_fixture.py').read_text()
exec(compile(earlier.split('\ndef main():',1)[0],str(HERE/'sparse_18origin_fixture.py'),'exec'))
rss_limit=2560*1024**2
def rss():
    v=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(v if sys.platform=='darwin' else 1024*v)
def guard(stage):
    a=rss()
    if a>rss_limit: raise MemoryError(f'{stage}: peak {a} crosses {rss_limit}')
    return a
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    assert int(os.environ.get(k,'3'))<=2, k
start=time.perf_counter(); stage={}
def tick(k,t):stage[k]=time.perf_counter()-t
t=time.perf_counter()
n=6;m=-1/2592;q=4+m;geo=geometry(n);U=initial(n,np.random.default_rng(173),True)
all_o=np.flatnonzero(geo[0][:,0]==0).tolist()
assert all_o==list(range(216))
parts=[all_o[i:i+18] for i in range(0,216,18)]
walk,rot=w.shifts(U,geo); H,even=w.form(geo,walk,rot,m);odd=np.setdiff1d(np.arange(len(U)),even)
guard('formed H')
Hkey=t_hash(H,'F');tick('H_form_and_hash',t);t=time.perf_counter()
trf,trs=get_lapack_funcs(('hetrf','hetrs'),(H,))
factor,piv,info=trf(H,lower=1,overwrite_a=1,lwork=64*len(H));assert info==0
assert np.shares_memory(H,factor);del H
guard('factored H');tick('one_hetrf',t);t=time.perf_counter()
fkey=t_hash(factor,'F');pkey=t_hash(piv);neg=0;lp=0;i=0
while i<len(piv):
    if piv[i]>0: v=[factor[i,i].real];i+=1
    else:
        assert piv[i]==piv[i+1]
        a,b,c=factor[i,i].real,factor[i+1,i+1].real,factor[i+1,i]
        L=(a+b)/2+np.copysign(np.hypot((a-b)/2,abs(c)),a+b)
        v=[L,(a*b-abs(c)**2)/L];i+=2
    assert all(np.isfinite(z) and z!=0 for z in v)
    neg+=sum(z<0 for z in v);lp+=sum(np.log(abs(z)) for z in v)
offset=int(neg)-6*len(even);assert offset%2==0
field,_=curvature(U,geo); req,cache=canonical_temporal(geo,walk,rot,w.adjoint(U),field,(2,))
identity={'schema':'E07-fused-12x18-v1','field_sha256':t_hash(np.ascontiguousarray(U,dtype='<f8')),
          'input_H_sha256':Hkey,'factor_sha256':fkey,'pivots_sha256':pkey,
          'source_sha256':sha(Path(__file__).read_bytes()),'sparse_source_sha256':sha(earlier.encode()),
          'parent_fixture_sha256':sha(ref.encode()),'mass':'-1/2592','spin':'AP time',
          'side':6,'source_time':0,'sink_time':2,'partition':parts,
          'projection_basis':'J1,J2 E,B,F C,Cgamma0',
          'backend':[platform.machine(),platform.python_version(),np.__version__,scipy.__version__],
          'thread_caps':{x:os.environ[x] for x in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS')}}
PK=sha(cjson(identity));batches=[]
tick('inertia_N6_gauge_cache_and_hashes',t)
for j,origins in enumerate(parts):
    t=time.perf_counter(); rhs=sparse_rhs(walk,rot,even,origins,q)
    Rkey=t_hash(rhs,'F'); assert rhs.shape==(7776,216)
    s0=time.perf_counter()
    x,info=trs(factor,piv,rhs,lower=1,overwrite_b=1)
    assert info==0 and np.shares_memory(x,rhs); del rhs
    guard('hetrs '+str(j));seconds_hetrs=time.perf_counter()-s0
    rows=[]
    for ii,o in enumerate(origins):
        p,r=reconstruct_and_check(x[:,12*ii:12*(ii+1)],o,even,odd,walk,rot,q)
        J,D=cached_one(field,p,o,req,cache)
        v=np.asarray([J[1],J[2],-D[2]])
        assert np.max(np.abs(v.imag))<1e-10 and np.all(np.isfinite(v))
        vals={'J':v[:2].real.tolist(),'D4':v[2].real.tolist()}
        rows.append(dict(origin=o,residual=r,marks=vals,marks_sha256=sha(cjson(vals))))
        del p
    del x
    batches.append(dict(batch=j,origins=origins,rhs_columns=216,rhs_sha256=Rkey,rows=rows,
                        batch_key=sha(cjson([PK,j,origins,Rkey])),hetrs_seconds=seconds_hetrs,
                        elapsed_seconds=time.perf_counter()-t,peak_so_far=guard('marks '+str(j))))
    print(f'BATCH {j}/11 origins {origins[0]}..{origins[-1]} elapsed {batches[-1]["elapsed_seconds"]:.3f}s',file=sys.stderr,flush=True)
assert [r['origin'] for b in batches for r in b['rows']]==all_o
assert t_hash(factor,'F')==fkey and t_hash(piv)==pkey
prior=json.loads((HERE/'sparse_18origin_receipt.json').read_text())
assert prior['origins']==batches[0]['origins'] and prior['rhs_sha256']==batches[0]['rhs_sha256']
difference=max(np.max(np.abs(np.asarray(a['marks'][k])-np.asarray(b['marks'][k]))) for a,b in zip(prior['rows'],batches[0]['rows']) for k in ('J','D4'))
assert difference<2e-11
print(json.dumps(dict(identity=identity,partition_key=PK,batches=batches,number_unique_marks=216,
    total_solved_rhs=2592,nrhs_resident=216,factorizations=1,hetrs_calls=12,pf_sign=int((-1)**(offset//2)),
    log_abs_pf=float(lp/2),max_residual=max(r['residual'] for b in batches for r in b['rows']),
    stage_seconds=stage,elapsed_seconds=time.perf_counter()-start,peak_rss_bytes=guard('final'),
    rss_stop_threshold_bytes=rss_limit,prior_batch0_max_mark_diff=float(difference),factor_persisted=False,
    scope='one deterministic original N6 field; 216 spatial probes are not independent draws'),indent=2,sort_keys=True))

