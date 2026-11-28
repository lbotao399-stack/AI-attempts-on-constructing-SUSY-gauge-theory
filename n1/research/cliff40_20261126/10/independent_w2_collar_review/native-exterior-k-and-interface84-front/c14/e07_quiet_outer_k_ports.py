from pathlib import Path
ss=Path('e07_full_e_plus_r.py').read_text().split('# Genuine signed source variation')[0]
# Avoid old artifacts in siblings by redirecting the prefix that builds inputs.
s0=Path('e07_full_e_native.py').read_text()
s1=s0.split("vv=[];ws=[];zs=[]")[0].replace('e07_full_e_den_ports.py','e07_quiet_k_den_ports.py').replace('e07_full_e_num_ports_', 'e07_quiet_k_setup_')
s2=ss.split('# Whole physical r=')[1]
exec(s1+'\n# Whole physical r='+s2)
# Rebuild original direct and active incidence, not just trust cached lists.
ns0={}
exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0],ns0)
assert kk not in ns0['ld'] and kk not in ns0['marked'] and kk not in ns0['A']
assert all(kk not in ns0['word'](x,ns0['plane'](a0,b0))for x,a0,b0 in ns0['inc'])
ws=[]
for xx in product(range(6),repeat=4):
 for a0 in range(4):
  for b0 in range(a0+1,4):
   ww=ns0['word'](xx,ns0['plane'](a0,b0))
   if kk in ww:ws.append((xx,a0,b0,ww))
assert len(ws)==6 and all(not set(ww)&set(active+[e]) for _,_,_,ww in ws)
for xx,a0,b0,ww in ws:
 for i in range(4):
  z=I.copy();s=np.eye(4)[i]
  for j,ed in enumerate(ww):
   x=s if ed==kk else uu[site(ed[0]),ed[1]]
   z=qmul(z,x if j<2 else x*Fconj)
  assert abs(z[0]-(i==0))<1e-15
# Native one-cut local overlap bounds in original spin/image frames.
LK=block_diag(*[bas(PP[2*kk[1]+h])for h in (0,1)])
RK=block_diag(*[bas(PP[2*kk[1]+h])for h in (1,0)])
RKT=RK.conj().T
ZAk=mm(mm(U10,get(Zi,Ki)),LK);ZkA=mm(mm(RKT,get(Ki,Zi)),L10);Zkk=mm(mm(RKT,get(Ki,Ki)),LK)
S0=mm(mm(RKT,get(Ki,[o])),S)
def cap(x):return up(x)+2e-10
pvals=[cap(a)for a in (ZAk,ZkA,Zkk)];sn=np.linalg.norm(S0)+2e-10
ys0=src(I,I)
p_left=[];r_left=[]
for z,_ in rn:
 p_left.append(mm((src(z,I)-ys0)[:,ids(Ki)],LK)); r_left.append(mm(src(I,z)[:,ids(Ki)],LK))
yst=np.array([np.linalg.norm(a+b)for a in r_left for b in p_left])
assert len(yst)==1296
print('quiet real k ports Ak/kA/kk, true local B0 arm',case,pvals,sn,'max original varying p,r-source left',max(yst))
d=dict(case=case,k=[list(kk[0]),kk[1]],geometry='quiet-rooted true physical U3 not in direct/Wactive/marked',Gamma_Ak=pvals[0],Gamma_kA=pvals[1],Gamma_kk=pvals[2],right_B0_norm_upper=sn,left_nodal_norms=yst.tolist())
Path(f'e07_quiet_outer_k_ports_{case}.json').write_text(json.dumps(d,indent=2))
# Literal nonflat direct replay of k before reporting the uniform cap proof.
# Choose one genuine nontrivial full-e orbit point and native physical p,r.
u=zs[19]; Y0=src(nd[p],nd[r])
YA=mm(Y0[:,ids(Zi)],L10); YK=mm(Y0[:,ids(Ki)],LK); bsrc=mm(Y0[:,srci],S)
BA=mm(mm(U10,get(Zi,[o])),S)
Ea0=Econst.copy()
for j,v in [(i0,qmul(nd[q],u)),(9,u)]:
 s=spl[j];X=Ea(0,I,v)
 Ea0[s,s]=mm(mm(LT10[s,24*j:24*(j+1)],X),R10[24*j:24*(j+1),s])
JJ=np.eye(120)+mm(Ea0,Z10); tA=np.linalg.solve(JJ,mm(Ea0,np.c_[BA,ZAk]))
ZZ=Zkk-mm(ZkA,tA[:,4:]); BB=S0-mm(ZkA,tA[:,:4]); YY=YK-mm(YA,tA[:,4:]); base_rhs=bsrc-mm(YA,tA[:,:4])
CC=np.block([[Z10,ZAk],[ZkA,Zkk]])
for ss in (-1,1):
 exq=A.quat(2,F(ss,1000))
 Ek=mm(mm(LK.conj().T,Ea(3,I,exq)),RK)
 JJk=np.eye(12)+mm(Ek,ZZ)
 g0=np.trace(mm(A.G[0],base_rhs-mm(YY,np.linalg.solve(JJk,mm(Ek,BB))))).real
 p0=lp(JJ)+lp(JJk)
 Zb=block_diag(Ea0,Ek);X=np.eye(132)+mm(Zb,CC)
 RZ=np.linalg.solve(X,mm(Zb,np.r_[BA,S0]))
 g1=np.trace(mm(A.G[0],bsrc-mm(np.c_[YA,YK],RZ))).real
 assert abs(lp(X)-p0)<1e-13 and abs(g0-g1)<1e-14
 print('literal conditioned full-source nonflat k split agrees direct 132',case,ss,float(g1),float(lp(X)))
