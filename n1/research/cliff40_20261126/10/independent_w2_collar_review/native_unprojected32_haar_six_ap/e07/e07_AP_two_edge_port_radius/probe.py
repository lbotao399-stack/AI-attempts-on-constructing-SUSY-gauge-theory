from pathlib import Path
import contextlib,io,hashlib,json
import numpy as np
p=Path(__file__).resolve().parent.parent/'e07_AP_two_edge_mixed_char_witness/check.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='69bd6d83040b63075c86bfd8968187ed61310f363156207e2925afb8050d801c'
s=p.read_text();s=s[:s.index('ref=contract')];g={'__file__':str(p),'__name__':'__replay__'}
with contextlib.redirect_stdout(io.StringIO()):exec(compile(s,str(p),'exec'),g)
Q,L,R,G,idx=[g[a] for a in ('Q','L','R','G','idx')]
mm=g['mm']
A=g['d']['curv']
c=A.sum(axis=0)-A[1]-A[18]
row=np.einsum('xpa,ps->xsa',c,g['BIVECTOR'][3:,0,:2].conj()).reshape(1296)/np.sqrt(486)
from scipy.linalg import cho_solve,det,solve
z=cho_solve(g['fac'],row); p0=mm(L.conj().T,row[:,None])
vi=[(0,1,3),(0,3,6),(0,1,212),(0,210,216),(0,1,210),(0,216,426)]
ir=np.array(sorted(set(sum(map(list,vi),[]))))
rs=[]
for i,j in ((0,0),(1,0),(0,1),(1,1)):
 q,r=(g['u1'] if not i else [.5,.5,-.5,.5],g['u2'] if not j else [.5,-.5,.5,-.5])
 du=np.zeros((48,48),complex)
 for k,(bb,tt) in enumerate((g['delta'](np.asarray(q),0),g['delta'](np.asarray(r),1))):
  a=slice(k*12,(k+1)*12); b=slice(24+k*12,24+(k+1)*12)
  du[a,a]=bb;du[b,b]=-bb;du[a,b]=tt.conj().T;du[b,a]=tt
 c=np.eye(48)+mm(du,G); C=solve(c,du,check_finite=False)
 d0=np.sqrt(det(c).real)
 zz=z[ir]-mm(L[ir],mm(C,p0))[:,0]
 Qs=Q[np.ix_(ir,ir)]-mm(L[ir],mm(C,R[ir].conj().T))
 f=[]
 for i,j,k in vi:
  a,b,c=[list(ir).index(x) for x in (i,j,k)]
  f.append(d0*(Qs[a,b]*zz[c]-Qs[a,c]*zz[b]+Qs[b,c]*zz[a]))
 rs.append(f)
z=np.array(rs)
print(json.dumps({'contrast_scaled_by_F00ref':[[x.real,x.imag] for x in z[0]-z[1]-z[2]+z[3]],'selected_triples':vi}))

