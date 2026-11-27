import datetime,gzip,hashlib,json,sys,time,zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parent
Q=Path(sys.argv[1])
sys.path.insert(0,str(P.parent/'patched'))
from wilson_gauge import geometry
from ward_sample import measure
import d4_capture as d
h=lambda b:hashlib.sha256(b).hexdigest()
utc=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ts=utc(); t=time.monotonic()
archive=(Q/'ward-a8-first.rows.gz').read_bytes()
matches=[]
for line in gzip.decompress(archive).splitlines():
    b,crc=line.rsplit(b' ',1)
    assert zlib.crc32(b)==int(crc)
    r=json.loads(b)
    if r['kind']=='start' and r['seed']==700050:matches.append((r,h(b)))
assert len(matches)==1
r,rs=matches[0]
N=Q/'start-700050.npy'; u=np.load(N,allow_pickle=False)
ref=json.loads((Q/'positive_start_receipt.json').read_text())
rawhash=h(np.ascontiguousarray(u,dtype='<f8').tobytes())
assert rawhash==ref['field_sha256']=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
origins=tuple(r.get('source_sites',[0])); assert origins==(0,)
assert u.shape==(6**4,4,4)
ms=[F(-1,2592),F(-1,5184),F(0)]
a=dict(format=d.FORMAT,upstream=d.PIN,side=6,origins=list(origins),masses=list(map(str,ms)),cuts=[1,2],spin='AP time',
       runtime={f:d.sha((Path(d.__file__).resolve().parent/f).read_bytes()) for f in d.RUNTIME})
g=geometry(6); framed,hook=d.capture_context(u,g,a)
marks=[]
for m,base in zip(ms,ref['masses']):
    o=measure(u,g,float(m),origins,d4_hook=hook)
    assert str(m)==base['m'] and o['sign']==base['sign']==1
    c,T,S=o['channels'][2]
    D=c[0]*T[1]-c[1]*T[0]; K=S[1]*T[0]-S[0]*T[1]
    lg=o['log_abs_pf']-base['log_abs_pf']; dD=D-base['D_single_field']; dK=K-base['N_single_field']
    assert abs(lg)<1e-7 and max(abs(dD),abs(dK))<1e-10
    zz=dict()
    if m==F(-1,5184):
        actual=r['base']
        de=float(np.max(abs(np.asarray(o['channels'])-actual['channels'])))
        dl=o['log_abs_pf']-actual['log_abs_pf']
        assert max(de,abs(dl))<1e-7 and actual['sign']==1
        zz.update(center_channels_vs_archive_max=de,center_logpf_vs_archive=dl)
    j=np.asarray(o['d4_links']); p=(j[0]-j[1])/2
    assert np.isfinite(j).all() and np.max(abs(j))>1e-9
    np.testing.assert_allclose(j[:,2],j[:,0]+j[:,1],rtol=3e-13,atol=3e-13)
    marks.append(dict(m=str(m),pf_sign=o['sign'],log_abs_pf=o['log_abs_pf'],source_residual=o['source_residual'],
        raw_links=j.tolist(),raw_D4=p.tolist(),max_abs_J=float(np.max(abs(j))),max_abs_D4=float(np.max(abs(p))),
        channels=o['channels'],positive_same_field_receipt_deltas=[lg,dD,dK],**zz))
print(json.dumps(dict(status='PASS',start_utc=ts,end_utc=utc(),elapsed_s=time.monotonic()-t,
    scope='one archived initialization, original O=(0,), raw engineering marks, no W0/W1 law or new chain',
    seed=700050,field_raw_sha256=rawhash,field_npy_sha256=h(N.read_bytes()),field_framed_sha256=framed,
    archive_sha256=h(archive),archive_row_sha256=rs,anchor=a,marks=marks),indent=2))

