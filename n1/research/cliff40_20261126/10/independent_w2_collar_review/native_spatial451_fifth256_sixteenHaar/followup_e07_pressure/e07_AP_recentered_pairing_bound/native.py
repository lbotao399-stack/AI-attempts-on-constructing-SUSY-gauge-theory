from pathlib import Path
import sys,hashlib,contextlib,io,runpy,json,time
import numpy as np
from scipy.linalg import eigvalsh
p=Path(__file__).resolve().parent.parent/'e07_AP_actual_Ritz_metric/native.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='58ebb9e4556bec9a757f40dd090299ed71157e597e2ca5b7851bfafcdbf31adf'
ll=io.StringIO()
with contextlib.redirect_stdout(ll): r=runpy.run_path(str(p))
g=r['g']; M=g['M']; A=g['As']; P=g['P']; B=g['bs'];q=g['dim']
S=np.block([[A,B],[B.conj().T,M]])
x=eigvalsh(S,check_finite=False,driver='evr')
assert min(x)>0
sx=x[q:]
assert np.max(abs(x[:q]*sx[::-1]-1))<1e-9
logdetA=2*np.log(np.real(np.diag(g['fac'][0]))).sum()
lz=3*(sum(np.log(sx))-logdetA)+np.sum(np.log1p(sx**-6))
row=json.loads(ll.getvalue())
row.update({'numeric_actual_one_field_full_Fock_log_Tr_G6':float(lz),'numeric_vacuum_recentered_ground_pressure_nats':float(3*(sum(np.log(sx))-logdetA)),'numeric_actual_Fock_excitations_pressure_nats':float(np.sum(np.log1p(sx**-6))),'sphere_outer_done':False})
print(json.dumps(row))

