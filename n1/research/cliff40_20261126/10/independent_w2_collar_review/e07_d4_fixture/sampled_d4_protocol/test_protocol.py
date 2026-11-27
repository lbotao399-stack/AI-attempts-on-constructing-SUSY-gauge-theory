import contextlib,importlib.util,io,json,os,sys,tempfile,zlib
from fractions import Fraction
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent; sys.path.insert(0,str(R/'patched'))
from wilson_gauge import geometry,initial
import ward_sample,bounded_ward,d4_capture
def load(n,path):
    s=importlib.util.spec_from_file_location(n,path); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
old=load('legacy_bounded',R/'legacy'/'bounded_ward.py')
old.measure=load('legacy_measure',R/'legacy'/'ward_sample.py').measure
def anchor(side,O,M):
    return dict(format=d4_capture.FORMAT,upstream=d4_capture.PIN,side=side,origins=list(O),
                masses=list(map(str,M)),cuts=[side//3-1,side//3],spin='AP time',
                runtime={f:d4_capture.sha((R/'patched'/f).read_bytes()) for f in d4_capture.RUNTIME})
def row(current,extended):
    identity=dict(kind='bounded_ward',step=0,proposal='initial',accepted=True)
    identity.update(log_envelope=current[0],wilson_price=current[2],trial_residual=current[3],
                    signed_weight=current[1][:,0].tolist(),
                    signed_channels=current[1][:,1:].reshape(3,3,3,2).tolist())
    if extended:identity['d4_capture']=current[4]
    return identity
def packet(r):
    s=json.dumps(r,separators=(',',':'),allow_nan=False).encode()
    return s+b' '+str(zlib.crc32(s)).encode()+b'\n'
def rejects(fn,msg):
    try:fn()
    except (ValueError,FileNotFoundError) as e: assert msg in str(e),(msg,str(e))
    else:raise AssertionError('fail-closed test did not reject')
N=4;O=(0,2,5); G=geometry(N);M=tuple(Fraction(j,5184) for j in (-2,-1,0))
A=anchor(N,O,M)
(R/'native_anchor_example.json').write_text(json.dumps(anchor(6,(0,21,111,126),M),indent=2,sort_keys=True)+'\n')
with tempfile.TemporaryDirectory(dir=R) as tmp:
    ap=Path(tmp)/'anchor.json'
    rejects(lambda:d4_capture.load_anchor(None,N,O,M),'requires explicit')
    with contextlib.redirect_stderr(io.StringIO()) as err:
        argv=sys.argv
        sys.argv=['bounded_ward','--center=-1/5184','--seed','173','--steps','1','--capture-d4']
        try:
            bounded_ward.main()
        except SystemExit as e:
            assert e.code==2 and 'requires --d4-anchor' in err.getvalue()
        else:raise AssertionError('missing CLI anchor did not fail')
        finally:sys.argv=argv
    ap.write_text(json.dumps({**A,'cuts':[0,2]}))
    rejects(lambda:d4_capture.load_anchor(ap,N,O,M),'geometry/masses')
    ap.write_text(json.dumps({**A,'runtime':{**A['runtime'],'ward_sample.py':'0'*64}}))
    rejects(lambda:d4_capture.load_anchor(ap,N,O,M),'runtime SHA')
    ap.write_text(json.dumps(A)); A=d4_capture.load_anchor(ap,N,O,M)
    fields=[]; test=[]
    for seed in (173,174):
        u=initial(N,np.random.default_rng(seed),True)
        a=old.observation(u,G,M,O); b=bounded_ward.observation(u,G,M,O)
        c=bounded_ward.observation(u,G,M,O,d4_anchor=A)
        assert packet(row(a,False))==packet(row(b,False))
        ext=row(c,True); meta=ext.pop('d4_capture')
        assert packet(ext)==packet(row(a,False))
        j=np.asarray(meta['raw_links']); js=np.asarray(meta['signed_weighted_links'])
        assert j.shape==(3,2,3,2) and np.max(abs(j))>1e-6
        np.testing.assert_array_equal(js,j*a[1][:,0,None,None,None])
        np.testing.assert_allclose(j[:,:,-1],j[:,:,0]+j[:,:,1],atol=1e-12)
        np.testing.assert_array_equal(np.asarray(meta['raw_D4']),-(j[:,1]-j[:,0])/2)
        assert meta['anchor_sha256']==d4_capture.sha(d4_capture.canon(A))
        _,hook=d4_capture.capture_context(u,G,A)
        rejects(lambda:hook(u.copy(),np.empty(0),np.empty(0),O[0]),'same-field')
        fields.append(meta['field_sha256'])
        test.append(dict(seed=seed,side=N,origins=O,legacy_crc_packet_sha256=d4_capture.sha(packet(ext)),
                         field_sha256=fields[-1],raw_link_max=float(np.max(abs(j))),d4_max=float(np.max(np.abs(meta['raw_D4']))),
                         no_envelope_change=True,legacy_packet_byte_equal=True))
    assert len(set(fields))==2
    print(json.dumps(dict(status='PASS',scope='two deterministic fields; no chain; N4 finite protocol validation only',fail_closed_tests=6,fields=test),indent=2,sort_keys=True))

