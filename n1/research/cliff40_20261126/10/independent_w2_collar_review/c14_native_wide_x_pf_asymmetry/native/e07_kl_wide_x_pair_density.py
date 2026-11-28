from pathlib import Path
from fractions import Fraction as F
import json
p=Path('e07_kl_wide_x_actual_signed_chart.py')
s=p.read_text().split('results=[]')[0]
exec(s)
U=II.copy()
D0=np.zeros_like(Hf); plus=np.zeros_like(Hf); minus=np.zeros_like(Hf)
p=((0,1,0,0),2); r=((3,1,0,0),2)
for edge,z in ((p,defineU(.0009,1)),(q,defineU(.00000025,3))):mat_add(z,edge,D0)
mat_add(defineU(.0009,1),r,plus)
mat_add(defineU(-.0009,1),r,minus)
Delta=minus-plus
B=np.eye(len(dofs))
obs=[]
for a,wt in zip(roots,weights):
 for vec in ang:
  qx=np.r_[float(a),float(mp.sqrt(1-a*a))*vec]
  W=D0+plus
  mat_add(qx,x,W)
  K=B+md(W,Hf)
  Z=np.linalg.solve(K,B)
  ZZ=md(Z.conj().T,Z)
  zr=float(np.max(np.sum(np.abs(ZZ),axis=1)))
  zz=float(np.linalg.norm(md(K,Z)-B))
  T=md(md(Delta,Hf),Z)
  Tm=md(md(Delta,Htf)-md(T,md(W,Htf)),Z)
  nT=float(np.linalg.norm(T,ord=2))
  tr=T.copy(); l=0.
  for j in range(1,11):
   l+=(-1)**(j+1)*np.trace(tr).real/(2*j)
   tr=md(tr,T)
  l1=np.trace(np.linalg.solve(B+T,Tm)).real/2
  obs.append([float(wt)/12,float(l),float(l1),zr,zz,nT])
print('native paired l0, l_m, G∞ inverse gram, inverse residual, |T|',[(min(r[i]for r in obs),max(r[i]for r in obs))for i in range(1,6)])
Path('e07_kl_wide_x_pair_density.json').write_text(json.dumps(dict(res=res,rt=rt,rows=obs),indent=2))
