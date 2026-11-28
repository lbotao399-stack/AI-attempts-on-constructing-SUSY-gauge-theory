from pathlib import Path
ss=Path('e07_full_e_plus_r.py').read_text().split('# Genuine signed source variation')[0]
# Avoid old artifacts in siblings by redirecting the prefix that builds inputs.
s0=Path('e07_full_e_native.py').read_text()
s1=s0.split("vv=[];ws=[];zs=[]")[0].replace('e07_full_e_den_ports.py','e07_quiet_kl_den_ports.py').replace('e07_full_e_num_ports_', 'e07_quiet_kl_setup_')
s2=ss.split('# Whole physical r=')[1]
exec(s1+'\n# Whole physical r='+s2)
# True physical two old/new ports; full projected mixed overlaps, not assumed zero.
ns0={}; exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0],ns0)
print(kk,lc)
assert not {kk,lc}&(ns0['ld']|set(ns0['marked'])|ns0['A'])
ww=[(x,a,b,ns0['word'](x,ns0['plane'](a,b)))for x in ns0['L']for a,b in ns0['dirs']]
gk=[z for z in ww if kk in z[3]]; gl=[z for z in ww if lc in z[3]]
assert len(gk)==len(gl)==6 and not any({kk,lc}<=set(z[3])for z in ww)
for w in gk+gl:
 assert not set(w[3])&set(active+[e])
 for j in range(4):
  p0=I.copy();node=np.eye(4)[j]
  for h,d in enumerate(w[3]):
   v=node if d in (kk,lc) else uu[site(d[0]),d[1]]
   p0=qmul(p0,v if h<2 else v*Fconj)
  assert abs(p0[0]-node[0])<1e-15
LK=block_diag(*[bas(PP[2*kk[1]+h])for h in (0,1)])
RK=block_diag(*[bas(PP[2*kk[1]+h])for h in (1,0)])
LL=block_diag(*[bas(PP[2*lc[1]+h])for h in (0,1)])
RL=block_diag(*[bas(PP[2*lc[1]+h])for h in (1,0)])
Uj={'A':U10,'k':RK.conj().T,'l':RL.conj().T}; Lj={'A':L10,'k':LK,'l':LL}
Ij={'A':Zi,'k':Ki,'l':Li}
Z={i+j:mm(mm(Uj[i],get(Ij[i],Ij[j])),Lj[j])for i in Ij for j in Ij}
caps={i:float(up(z)+2e-10)for i,z in Z.items()}
S0={i:mm(mm(Uj[i],get(Ij[i],[o])),S)for i in Ij}
br={i:float(np.linalg.norm(s)+2e-10)for i,s in S0.items()}
yy0=src(I,I); dd={}
for key in ('k','l'):
 xp=np.array([mm((src(z,I)-yy0)[:,ids(Ij[key])],Lj[key]) for z,_ in rn])
 xr=np.array([mm(src(I,z)[:,ids(Ij[key])],Lj[key]) for z,_ in rn])
 dd[key]=[float(np.linalg.norm(a+b)) for a in xr for b in xp]
 print('physical two exterior k/l own left native all-p/r',case,key,max(dd[key]),'right',br[key])
d=dict(case=case,k=kk,l=lc,projection_caps=caps,right_B=br,old_node_order='r_outer_p_inner',left_nodal=dd)
Path(f'e07_exact_shell_reference_probe_ports_{case}.json').write_text(json.dumps(d,indent=2))
print('full physical two-quiet projected native direct cross/old overlap',case,caps)
# Nonflat direct 144 replay for two genuinely simultaneously moved real legs.
u=zs[19]; Y0=src(nd[p],nd[r])
Y={i:mm(Y0[:,ids(Ij[i])],Lj[i])for i in Ij}; bsrc=mm(Y0[:,srci],S)
Eold=Econst.copy()
for j,v in [(i0,qmul(nd[q],u)),(9,u)]:
 s=spl[j];X=Ea(0,I,v)
 Eold[s,s]=mm(mm(LT10[s,24*j:24*(j+1)],X),R10[24*j:24*(j+1),s])
# First remove the true fully coupled e,p,r,w A law.
JA=np.eye(120)+mm(Eold,Z['AA'])
AX=np.linalg.solve(JA,mm(Eold,np.c_[S0['A'],Z['Ak'],Z['Al']]))
YA=bsrc-mm(Y['A'],AX[:,:4])
b1={i:S0[i]-mm(Z[i+'A'],AX[:,:4])for i in 'kl'}
l1={i:Y[i]-mm(Y['A'],AX[:,4+12*j:16+12*j])for j,i in enumerate('kl')}
G1={i+j:Z[i+j]-mm(Z[i+'A'],AX[:,4+12*u:16+12*u])for i in 'kl'for u,j in enumerate('kl')}
ZZ=np.block([[Z[i+j]for j in 'Akl']for i in 'Akl'])
for flip,turn in ((0,0),(-1,1),(1,-1),(1,1)):
 Ke=mm(mm(LK.conj().T,Ea(3,I,A.quat(2,F(9*flip,1000)))),RK)
 Le=mm(mm(LL.conj().T,Ea(3,I,A.quat(3,F(turn,1250)))),RL)
 assert (np.linalg.norm(Ke)>1e-3 and np.linalg.norm(Le)>1e-3) if flip else (np.linalg.norm(Ke)==np.linalg.norm(Le)==0)
 # Then real l, carrying mixed couplings into the final k contraction.
 JL=np.eye(12)+mm(Le,G1['ll'])
 XL=np.linalg.solve(JL,mm(Le,np.c_[b1['l'],G1['lk']]))
 bk=b1['k']-mm(G1['kl'],XL[:,:4]); lk=l1['k']-mm(l1['l'],XL[:,4:])
 kk0=G1['kk']-mm(G1['kl'],XL[:,4:])
 JK=np.eye(12)+mm(Ke,kk0)
 Sqr=YA-mm(l1['l'],XL[:,:4])-mm(lk,np.linalg.solve(JK,mm(Ke,bk)))
 g1=np.trace(mm(A.G[0],Sqr)).real; pf1=lp(JA)+lp(JL)+lp(JK)
 Eful=block_diag(Eold,Ke,Le);Jd=np.eye(144)+mm(Eful,ZZ)
 dd=np.linalg.solve(Jd,mm(Eful,np.r_[S0['A'],S0['k'],S0['l']]))
 v=bsrc-mm(np.c_[Y['A'],Y['k'],Y['l']],dd)
 g2=np.trace(mm(A.G[0],v)).real;pf2=lp(Jd)
 assert abs(g2-g1)<1e-14 and abs(pf2-pf1)<1e-13
 l0=lp(np.eye(12)+mm(Le,Z['ll'])); k0=lp(np.eye(12)+mm(Ke,Z['kk']))
 gapl=lp(JL)-l0; gapk=lp(JK)-k0
 assert abs(gapl)<5e-5 and abs(gapk)<5e-4
 print('actual bare local Pf versus fully transported l and k log remainder',case,flip,turn,float(gapl),float(gapk),float(l0),float(k0))
 print('nonflat native physical paired k,l full144 vs sequential A,l,k',case,flip,turn,float(g2),float(pf2))
