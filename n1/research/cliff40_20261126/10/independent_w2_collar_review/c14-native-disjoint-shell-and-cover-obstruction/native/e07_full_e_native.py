from pathlib import Path
# All unchanged true native ports and source; remove one-dimensional output/scan.
text=Path('e07_angle_num_ports.py').read_text()
head=text.split('# Nonflat frozen 9-coordinate')[0]
head=head.replace('e07_angle_den_ports.py','e07_full_e_den_ports.py').replace('e07_angle_num_ports_{case}.json','e07_full_e_num_ports_{case}.json')
exec(head)
import mpmath as mp
mp.mp.dps=90
# All moving Wilson exponents exactly linear in real e components.
nd={ed:A.quat(j%3+1,F(j+1,37))for j,ed in enumerate(active)}
W0=nd[q]
basef=lambda a: uu[site(a[0]),a[1]]
Fconj=np.array([1.,-1.,-1.,-1.])
def pla(w,z):
 x=I.copy()
 for j,ed in enumerate(w):
  h=z if ed==e else qmul(W0,z) if ed==q else nd[ed] if ed in nd else basef(ed)
  if j>=2:h=h*Fconj
  x=qmul(x,h)
 return x[0]
coeff=[8*sum(pla(w,z)for w in Fwords)for z in np.eye(4)]
aa=list(map(lambda z:mp.mpf(str(z)),coeff));rho=mp.sqrt(sum(z*z for z in aa))
# m_j of x=(e·a/rho) using exact Chebyshev U combinatorics.
def bseries(n):
 z=(rho/2)**n/mp.factorial(n); s=z
 for k in range(1,241):z*=rho**2/(4*k*(k+n));s+=z
 assert z/s<mp.mpf('1e-160') and rho**2/(4*241*(241+n))<mp.mpf('.03')
 return s
bc=[bseries(k) for k in range(12)]
def nextp(l):
 u=[F(0)]*(len(l)+1)
 for k,z in enumerate(l):
  u[k]+=z
  if k:u[k-1]-=z/2
  u[k+1]-=z/2
 return u
m=[];pU=[F(1)]
for j in range(10):
 m.append(rho**j*sum(mp.mpf(u.numerator)/u.denominator*(k+1)*bc[k+1]/bc[1]for k,u in enumerate(pU)))
 pU=nextp(pU)
K=5
BBH=mp.matrix([[m[i+j]for j in range(K)]for i in range(K)])
pol=mp.lu_solve(BBH,mp.matrix([-m[i+K]for i in range(K)]))
nodes0=np.sort(np.roots([1]+list(map(float,pol))[::-1]).real)
rx=[mp.findroot(lambda y: y**5+sum(pol[k]*y**k for k in range(5)),(v-.01,v+.01),tol=mp.mpf('1e-77'))for v in nodes0]
rw=mp.lu_solve(mp.matrix([[v**k for v in rx]for k in range(5)]),mp.matrix(m[:5]))
assert min(rx)>0 and max(rx)<2*rho and min(rw)>0
# Store exact rational approximations independent of the computed orthogonal polynomial.
rxF=[F(mp.nstr(v,75))for v in rx]; rwF=[F(mp.nstr(v,75))for v in rw]; mF=[F(mp.nstr(v,75))for v in m]
mres=max(abs(sum(w*x**k for x,w in zip(rxF,rwF))-mF[k])for k in range(10))
assert mres<F('1e-60')
# True degree8 S2 rule: Gauss5 polar cos nodes, 9 root-of-unity azimuths.
Uang,Wang=np.polynomial.legendre.leggauss(5)
assert max(abs(sum(w*x**k/2 for x,w in zip(Uang,Wang))-((k+1)**-1 if k%2==0 else 0))for k in range(10))<3e-15
first=np.array(coeff)/float(rho); x0=I-first
# a almost e0; stable explicit Householder uses e0+a, then negates columns.
u=I+first
F4=-np.eye(4)+2*np.outer(u,u)/np.dot(u,u)
assert np.max(np.abs(F4[:,0]-first))<4e-15 and np.max(np.abs(mm(F4.T,F4)-np.eye(4)))<4e-15
# Reuse genuinely disjoint ten physical ports, not separate marginal models.
Zi=pairs(active+[e]); assert len(set(Zi))==20
L10=block_diag(L,*[bas(PP[h])for h in (0,1)]); R10=block_diag(R,*[bas(PP[h])for h in (1,0)])
LT10=L10.conj().T; U10=R10.conj().T
Z10=mm(mm(U10,get(Zi,Zi)),L10); upZ=up(Z10); assert upZ<.071
F0Y=src(nd[p],nd[r]); LL10=mm(F0Y[:,ids(Zi)],L10); R10S=mm(mm(U10,get(Zi,[o])),S); SY=mm(F0Y[:,srci],S)
assert np.linalg.norm(LL10)<.075 and np.linalg.norm(R10S)<.00014
I120=np.eye(120); spl=[slice(i*12,(i+1)*12)for i in range(10)]
Econst=np.zeros((120,120),complex)
for i,(xx,a0) in enumerate(active):
 if (xx,a0)==q:continue
 s=spl[i]; Econst[s,s]=mm(mm(LT10[s,24*i:24*(i+1)],Ea(a0,I,nd[(xx,a0)])),R10[24*i:24*(i+1),s])
i0=active.index(q)
def eval_native(z):
 Uc=Econst.copy()
 for i,zz in [(i0,qmul(W0,z)),(9,z)]:
  s=spl[i]; EE=Ea(0,I,zz)
  ll=LT10[s,24*i:24*(i+1)];rr=R10[24*i:24*(i+1),s]
  Uc[s,s]=mm(mm(ll,EE),rr)
  assert np.max(np.abs(mm(mm(ll.conj().T,Uc[s,s]),rr.conj().T)-EE))<1e-14
 J=I120+mm(Uc,Z10); K=mm(Uc,R10S);w=np.linalg.solve(J,K)
 assert np.linalg.norm(mm(J,w)-K)<2e-16 and np.linalg.norm(w)<.0007
 g=np.trace(mm(A.G[0],SY-mm(LL10,w))).real
 Pf=np.exp(lp(J)); assert abs(g)<1e-6 and .5<Pf<1.
 return np.array([g*Pf,Pf])
def node(x,uc,az):
 s=np.sqrt(1-uc*uc);v=np.array([x,* (np.sqrt(1-x*x)*np.array([s*np.cos(az),s*np.sin(az),uc]))])
 return mm(F4,v[:,None])[:,0]
vv=[];ws=[];zs=[]
for a,w in zip(rx,rw):
 x=1-float(a/rho)
 for u,ww in zip(Uang,Wang):
  for k in range(11):
   zz=node(x,u,2*np.pi*k/11)
   ws.append(float(w)*ww/22); vv.append(eval_native(zz)); zs.append(zz)
vv=np.array(vv);ws=np.array(ws); out=np.einsum('i,ij->j',ws,vv,optimize=False)
qm=np.einsum('i,ij,i->j',ws,np.array(zs),vv[:,0],optimize=False)
assert len(vv)==275 and abs(sum(ws)-1)<1e-14
print('actual complete SU2 e Haar',case,'coeff',coeff,'native 275 normalized averages Q,P',out,'ratio',out[0]/out[1],flush=True)
# Physical common absolute weight relative to actual homogeneous Pf.
phi_log=-lp(np.eye(24)-mm(ef,get(fi,fi))); loss=0.
for xx in product(range(6),repeat=4):
 v=site(xx)
 for a0 in range(4):
  for b0 in range(a0+1,4):
   ya=tuple(geo[0][geo[1][v,a0]]);yb=tuple(geo[0][geo[1][v,b0]])
   w=[(xx,a0),(ya,b0),(yb,a0),(xx,b0)]
   if w not in Fwords:loss+=8*(pla(w,I)-1)
ww=mp.exp(mp.mpf(str(phi_log+loss-80)))*2*bc[1]/rho
receipt=dict(sheet=case,coeff=coeff,rho=mp.nstr(rho,55),moment_resid=str(mres),Q_center=str(float(out[0])),P_center=str(float(out[1])),projected_connector=upZ,source_L_Frob=float(np.linalg.norm(LL10)),source_R_Frob=float(np.linalg.norm(R10S)),physical_common_weight=mp.nstr(ww,45),radial_nodes=list(map(str,rxF)),radial_weights=list(map(str,rwF)),rho_scaled_moments=list(map(str,mF)),q_first_map=qm.tolist(),base_source_abs=abs(float(np.trace(mm(A.G[0],SY)).real)),max_q=float(np.max(abs(vv[:,0]))),min_P=float(np.min(vv[:,1])),max_P=float(np.max(vv[:,1])))
Path(f'e07_full_e_native_{case}.json').write_text(json.dumps(receipt,indent=2))
