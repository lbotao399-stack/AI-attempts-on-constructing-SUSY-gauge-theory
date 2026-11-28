import runpy,sys,contextlib,io,json,itertools
from pathlib import Path
from hashlib import sha256
f=Path('broad-pf.py')
assert sha256(f.read_bytes()).hexdigest()=='3048c242aaff2774a8eb3d3239042f6684cc2791b63ba2a9e1729f836a06316c'
sys.argv=[str(f)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(str(f),run_name='__main__')
g=c['a']['c']['env'];P,M=g['plus'],g['minus'];q,s,r=map(int,g['src']);w=q
active={(q,1),(s,1),(r,1),(w,0)}
cand=[(int(n[w,i]),0) for i in [1,2,3] for n in [P,M]]
assert len(set(cand))==6
C={p:[] for p in cand}
for u in range(1296):
 for k in range(4):
  for j in range(k+1,4):
   x=u;face=[];z=1
   for i,sigma in [(k,1),(j,1),(k,-1),(j,-1)]:
    if sigma==1:face.append((x,i)); x=int(P[x,i])
    else: x=int(M[x,i]);face.append((x,i))
   assert x==u
   cs=[a for a in face if a in C]
   assert len(cs)<=1
   if cs:
    for a,b in face:z*=int(g['defect'][a,b,0])
    C[cs[0]].append((u,k,j,sorted(set(face)&active),z))
A=[]
for a in cand:
 assert len(C[a])==6
 share=[f for f in C[a] if f[3]]
 assert len(share)==1
 assert share[0][-1]==1
 other=sum(z for u,k,j,t,z in C[a] if not t)
 A.append(dict(site_mu=a,coords=g['x'][a[0]].tolist()+[a[1]],unrelated_five_centre_sign_sum=other,active_face=share[0],faces=C[a]))
assert A[0]['active_face'][3]==sorted({(q,1),(s,1),(w,0)})
assert all(x['active_face'][3]==[(w,0)] for x in A[1:])
raw=[]
for bits in itertools.product([1,-1],repeat=6):
 u=g['defect'].copy()
 for b,(i,d) in zip(bits,cand):u[i,d,0]=b
 _,W=g['curvature'](u,g['geo'])
 t=sum(x['unrelated_five_centre_sign_sum']*b for x,b in zip(A,bits))
 n=sum(q['unrelated_five_centre_sign_sum'] for q in A)
 assert int(W)==24+(n-t)+(6-sum(bits))
 raw.append(dict(centres=bits,w_linear_coeff=8*sum(bits[1:]),signed_shared=bits[0],unrelated_true_wilson_log_loss=8*(n-t),actual_all_active_identity_W=int(W)))
print(json.dumps(dict(status='ACTUAL_EXPOSED_SIX_SPECTATOR_CENTER_CUBATURE_NATIVE_SIGN_SCOPED',orbit_and_geometry_verified=64,
 spectators=A,center_sector_maps=raw,all_active_marks_and_Pf_unchanged_at_every_spectator_center=True)))
