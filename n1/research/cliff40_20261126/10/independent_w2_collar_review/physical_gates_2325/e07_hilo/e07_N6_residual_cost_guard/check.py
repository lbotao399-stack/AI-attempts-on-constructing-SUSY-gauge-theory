from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
from scipy.sparse.csgraph import reverse_cuthill_mckee
import sys,runpy,io,hashlib,json,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2])
res=base/'e07_sparse_residual_gate'/'check.py'; cert=base/'e07_outward_native_logpf'/'check.py'
n2=base/'e07_odd_screw_full_pf'/'check.py';geom=base/'e07_sparse_det_fill'/'check.py'
PIN={'e07_sparse_residual_gate': 'f090a2647cd8ece2e8400e0d2002638eb46bec7520ff8f5beae28fa725a6311b', 'e07_outward_native_logpf': '90083e5aa330d246c1563d54b11db363adb518b961195ce92b39e32e63c76639', 'e07_odd_screw_full_pf': 'e9bb456f9ab684981ae044c011642a5036260651332a1c30c90b60a58330b526', 'e07_sparse_det_fill': '2277fce23281f7e28ef15f6e54282a644d2c5599394d91e1d4722f61173077af'}
def load(path,args):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==PIN[path.parent.name]
    old=sys.argv;sys.argv=[str(path)]+list(map(str,args))
    with redirect_stdout(io.StringIO()):g=runpy.run_path(str(path))
    sys.argv=old;return g
r=load(res,[native,cert,n2]); sym=load(geom,[native,n2]); z=r['z'];ln=r['ln'];dec=r['dec']
G=sym['G'];g=G.copy(); n=len(g);alive=(1<<n)-1
ds=[]; order=reverse_cuthill_mckee(sym['S'],symmetric_mode=True)
for k in order:
    k=int(k); nb=g[k]&alive;ds.append(nb.bit_count())
    alive^=1<<k
    for j in sym['bits'](nb):g[j]=(g[j]|nb)&~((1<<j)|(1<<k))
up=sum(d*d for d in ds); total=sum((d+1)**2 for d in ds)
slots=n+2*sum(ds)
assert up==31125343 and slots==261322 and total==up+slots
CUT=2**32
def fp_envelope(T,td,L,U):
    # This calibration uses four real binary64 GEMMs per product plus positive envelope.
    # Never use a small-residual heuristic as an exact-zero test.
    if any(not np.isfinite(a).all() or np.max(abs(a.real)+abs(a.imag))>CUT for a in (L,U)):
        raise ArithmeticError('FP_RANGE')
    nb=len(L)//12; est=F(0); paths=skips=0
    for i in range(nb):
        row=[F(0)]*12
        for j in range(nb):
            S=np.s_[12*i:12*i+12,12*j:12*j+12]
            ex,ey=(a[S] for a in T)
            d=ex/td; e=ey/td
            A=np.zeros((12,12));B=A.copy();C=A.copy();m=0
            for k in range(nb):
                a=L[12*i:12*i+12,12*k:12*k+12]
                b=U[12*k:12*k+12,12*j:12*j+12]
                if not np.any(a) or not np.any(b):skips+=1;continue
                A+=a.real@b.real-a.imag@b.imag
                B+=a.real@b.imag+a.imag@b.real
                C+=(abs(a.real)+abs(a.imag))@(abs(b.real)+abs(b.imag))
                m+=1
            paths+=m
            if not m and not (np.any(ex) or np.any(ey)):continue
            gamma=F(64+4*m,(1<<53)-(64+4*m))
            tiny=F(1,1<<900)
            pr,pi=d-A,e-B
            for l in range(12):
                for o in range(12):
                    v,w=(F(float(x[l,o])) for x in (d,e))
                    rr,ri=(F(float(x[l,o])) for x in (pr,pi))
                    s=(F(float(C[l,o]))+tiny)/(1-gamma)
                    y=abs(v-F(int(ex[l,o]),td))+abs(w-F(int(ey[l,o]),td))
                    row[l]+=abs(rr)+abs(ri)+y+4*gamma*(abs(v)+abs(w)+s)+4*tiny
        est=max(est,max(row))
    return est,paths,skips
out=[]
with np.errstate(divide='ignore',invalid='ignore',over='ignore'):
    for j,ap in enumerate((True,False)):
        D,A=z['make'](z['geo'](1),ap);e,o=z['ep'],z['op'];T,td=r['exactS'](D,e,o)
        # True power of two positive congruence on retained coordinates.
        ee=(-1,0,1,1,0,-1,1,0);v=np.repeat(ee,12)
        sc=(1<<((v[:,None]+v[None,:])+2))
        TT=tuple(a*sc for a in T);tt=td*4
        Fp=(TT[0]+1j*TT[1])/tt; L,U=r['blocklu'](Fp)
        lo,hi,certification=r['certify'](TT,tt,L,U,len(o))
        dl,dh=ln(F(2));logdetS=12*sum(ee)
        lo-=logdetS*dh;hi-=logdetS*dl
        ref=list(map(F,r['r']['out'][j]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi
        B,paths,skips=fp_envelope(TT,tt,L,U)
        Q,_=r['residual_num'](TT,tt,L,U)
        assert 0<Q<=B
        # Use previously exact rational reported inv bounds rounded safely UP for display comparison.
        Lb,Ub=(F(float(np.nextafter(z,np.inf))) for z in certification['triangular_inv_norm_upper'])
        rho=B*Lb*Ub
        fp_width_passes_1e9=bool(rho*len(L)<F(1,10**9))
        wrong=U.copy()
        # Simulate illicit approximate-zero skipping by zeroing an actually nonzero whole factor block.
        block=wrong[:12,12:24].copy();assert np.any(block);wrong[:12,12:24]=0
        try:r['certify'](TT,tt,L,wrong,len(o))
        except ArithmeticError as err:reject=str(err)
        else:raise AssertionError('nonzero skip packed sign gate did not reject')
        out.append(dict(AP=ap,positive_congruence_det_power_of_two=logdetS,minus_logdet_scale_enclosure=[dec(lo,0,20),dec(hi,1,20)],
             contains_exact_native_CRT=True,orientation_independent_W=True,exact_sparse_residual_upper=float(Q),
             directed_binary64_residual_upper=float(B),directed_to_exact_residual_ratio=float(B/Q),
             directed_log_pf_full_width_proxy=float(rho*len(L)),directed_passes_1e_9=fp_width_passes_1e9,executed_dense_12_products=paths,
             structural_zero_candidates_skipped=skips,illegal_nonzero_skip=reject))
print(json.dumps(dict(status='PASS',N2_scaled_AP_P=out,N6_PLAN_ONLY=dict(
    fixed_symbolic_factor_block_multiplications=up,exact_residual_block_multiplications=total,
    residual_real_GEMMs=5*total,residual_real_mac_estimate=5*total*12**3,
    rho_target_if_width_1e_9='approximately <=1.286e-13 before pivot-log errors',
    packed_factor_values_bytes=slots*2304,row_stream_temp_bound_bytes=n*12*12*(2*16+2*8),
    actual_N6_factor_or_residual_run=False),thermal_trace_error_certified=False),indent=2))
