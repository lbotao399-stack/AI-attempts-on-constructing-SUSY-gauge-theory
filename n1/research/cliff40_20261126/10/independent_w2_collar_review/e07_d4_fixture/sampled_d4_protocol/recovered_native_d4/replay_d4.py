import datetime,gzip,hashlib,json,sys,time,zlib
from fractions import Fraction
from pathlib import Path
import numpy as np
base=Path(sys.argv[1])
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'patched'))
from wilson_gauge import geometry
import d4_capture as d
from bounded_ward import observation
def sh(b):return hashlib.sha256(b).hexdigest()
def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat()
utc=stamp(); start=time.monotonic()
data=(base/'bounded-first294.rows.gz').read_bytes()
orig=[]
for line in gzip.decompress(data).splitlines():
    s,c=line.rsplit(b' ',1); row=json.loads(s)
    assert zlib.crc32(s)==int(c)
    if (row['seed'],row['step'])==(819000,0):orig.append((row,sh(s)))
assert len(orig)==1
r,row_sha=orig[0]; S=int(r['side']); assert S==6
O=tuple(r['source_sites']); M=tuple(Fraction(m) for m in r['masses']); assert len(O)==4 and len(M)==3
N=base/'field-819000-0.npy'; U=np.load(N,allow_pickle=False)
assert U.shape==(S**4,4,4) and np.isfinite(U).all()
runtime=Path(d.__file__).resolve().parent
a=dict(format=d.FORMAT,upstream=d.PIN,side=S,origins=list(O),masses=list(map(str,M)),cuts=[S//3-1,S//3],
       spin='AP time',runtime={f:d.sha((runtime/f).read_bytes()) for f in d.RUNTIME})
x,b,E,res,side=observation(U,geometry(S),M,O,d4_anchor=a)
diff=dict(logW0=x-r['log_envelope'],action=E-r['wilson_price'],
          signed_Pf_max=float(np.max(abs(b[:,0]-r['signed_weight']))),
          signed_legacy_max=float(np.max(abs(b[:,1:].reshape(3,3,3,2)-r['signed_channels']))))
assert abs(diff['logW0'])<1e-7 and abs(diff['action'])<1e-10
assert diff['signed_Pf_max']<1e-8 and diff['signed_legacy_max']<1e-8
j=np.asarray(side['raw_links']); D=np.asarray(side['raw_D4']); W=np.asarray(side['signed_weighted_links'])
assert np.isfinite(j).all() and np.max(abs(j))>1e-6
np.testing.assert_allclose(j[:,:,2],j[:,:,0]+j[:,:,1],atol=3e-13,rtol=3e-13)
np.testing.assert_array_equal(D,(j[:,0]-j[:,1])/2)
np.testing.assert_array_equal(W,j*b[:,0,None,None,None])
print(json.dumps(dict(status='PASS',start_utc=utc,end_utc=stamp(),elapsed_s=time.monotonic()-start,
    source_archive_sha256=sh(data),source_archive_row_sha256=row_sha,field_npy_sha256=sh(N.read_bytes()),
    seed=r['seed'],step=r['step'],source_residual=float(res),legacy_deltas=diff,
    max_abs_raw_J=float(np.max(abs(j))),max_abs_raw_D4=float(np.max(abs(D))),
    scoped_sidecar=side,anchor=a,scope='one recovered real retained early field, unchanged W0, same pre-existing proposal row, no transitions or W1 switch'),indent=2))

