from pathlib import Path
from contextlib import redirect_stdout
import sys,io,runpy,json,hashlib,numpy as np
from scipy.sparse.csgraph import reverse_cuthill_mckee
from packed_lu import plan,factor,bits
here=Path(sys.argv[1]); native=Path(sys.argv[2]);prior=here/'e07_sparse_det_fill'/'check.py';n2=here/'e07_odd_screw_full_pf'/'check.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='2277fce23281f7e28ef15f6e54282a644d2c5599394d91e1d4722f61173077af'
orig=sys.argv;sys.argv=[str(prior),str(native),str(n2)]
with redirect_stdout(io.StringIO()): data=runpy.run_path(str(prior))
sys.argv=orig
G=data['G'];csr=data['S'];z=data['z']
P=plan(G,reverse_cuthill_mckee(csr,symmetric_mode=True))
assert P.size==648 and P.values_bytes==602085888 and P.max_front==305
try: factor(P,{},positive_orientation_attestation=True)
except PermissionError:guard=True
else:raise AssertionError('N6 factor not blocked')
def pack(A):
    n=len(A)//12;g=[0]*n;D={}
    for i in range(n):
        for j in range(n):
            a=A[12*i:12*i+12,12*j:12*j+12]
            if i==j or np.any(a) or np.any(A[12*j:12*j+12,12*i:12*i+12]):
                D[i,j]=a.copy()
                if i!=j:g[i]|=1<<j
    return g,D
fixtures=[]
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    for ap in (True,False):
        D,A=z['make'](z['geo'](1),ap);e,o=z['ep'],z['op']
        No=D[np.ix_(o,o)]-4*np.eye(len(o))
        S=D[np.ix_(e,e)]-D[np.ix_(e,o)]@(.25*np.eye(len(o))-.0625*No)@D[np.ix_(o,e)]
        g,b=pack(S)
        r=factor(plan(g,range(8)),b,positive_orientation_attestation=True)
        exact=z['pf_float'](A)[1];err=abs(exact-(r['half_logdet']+len(o)*np.log(4)/2))
        assert err<1e-10
        fixtures.append(dict(test='native_N2_AP' if ap else 'native_N2_P',out=r,absolute_reference_error=err))
    # Actual Wilson projector/covariant hop blocks on a four-site open cut, no fake graph weights.
    PS=z['PROJECTORS']; U=z['U']
    from wilson_gauge import adjoint
    H=np.zeros((48,48),complex)
    for i in range(4):H[12*i:12*i+12,12*i:12*i+12]=4*np.eye(12)
    for i,d in enumerate((0,1,2)):
        R=adjoint(U[0,d])
        H[12*i:12*i+12,12*(i+1):12*(i+2)]=-np.kron(PS[2*d],R)
        H[12*(i+1):12*(i+2),12*i:12*i+12]=-np.kron(PS[2*d+1],R.T)
    g,b=pack(H); assert sum(map(int.bit_count,g))==6
    v1=factor(plan(g,(0,1,2,3)),b,positive_orientation_attestation=True)
    v2=factor(plan(g,(3,2,1,0)),b,positive_orientation_attestation=True)
    assert abs(v1['half_logdet']-v2['half_logdet'])<1e-12
    assert abs(v1['half_logdet']-np.linalg.slogdet(H)[1]/2)<1e-12
    bad=b.copy();bad[0,0]=-np.eye(12,dtype=complex)
    try:factor(plan(g,range(4)),bad,positive_orientation_attestation=True)
    except (ArithmeticError,np.linalg.LinAlgError):block_negative=True
    else:raise AssertionError('negative pivot not rejected')
    try:factor(plan(g,range(4)),b,positive_orientation_attestation=False)
    except ValueError:block_sign=True
    else:raise AssertionError('unknown sign not rejected')
    missing=b.copy();del missing[(0,1)]
    try:factor(plan(g,range(4)),missing,positive_orientation_attestation=True)
    except ValueError:block_missing=True
    else:raise AssertionError('missing slot not rejected')
    fixtures.append(dict(test='native_open_path_reversal',present_blocks=len(b),
        determinant_error=abs(v1['half_logdet']-v2['half_logdet']),normal=v1,reverse=v2))
print(json.dumps(dict(status='PASS',N6_allocation_guard=guard,N6_next_plan=dict(sites=P.size,packed_values_bytes=P.values_bytes,
    max_front=P.max_front,plan_sha256=P.hash,status='PLAN_ONLY_NO_FACTOR'),
    failed_closed_negative_pivot=block_negative,failed_closed_missing_input=block_missing,failed_closed_unknown_orientation=block_sign,fixtures=fixtures),indent=2))
