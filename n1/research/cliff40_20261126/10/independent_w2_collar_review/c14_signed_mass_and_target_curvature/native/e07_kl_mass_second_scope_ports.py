from pathlib import Path
# Build original selected 300 native RHS at zero and their true mass derivative,
# holding the literal quaternion chart and original gauge source fixed.
s=Path('e07_quiet_kl_den_ports.py').read_text().replace('e07_quiet_kl_den_port_','e07_second_m_den_port_')
s=s.replace('out=np.zeros(','out=np.zeros(') # unchanged dimensions
s=s.replace('for k in product(range(6),repeat=3):','outT=np.zeros_like(out)\noutTT=np.zeros_like(out)\nfor k in product(range(6),repeat=3):',1)
s=s.replace(' out[k]=np.linalg.solve(mat,rhs)*np.repeat(pht,12)',' W0s=np.linalg.solve(mat,rhs)\n out[k]=W0s*np.repeat(pht,12)\n Wt=-np.linalg.solve(mat,W0s)\n outT[k]=Wt*np.repeat(pht,12)\n outTT[k]=-2*np.linalg.solve(mat,Wt)*np.repeat(pht,12)')
s=s.replace('ns={}','$TANGENT$\nns={}',1)
tan="""
baset=np.fft.ifftn(outT,axes=(0,1,2)).reshape(V,6,12,len(didx)).transpose(1,0,2,3).reshape(nv,len(didx))
FJ=np.eye(24)+mm(ef,base[flat(fi)][:,fidx])
FJT=mm(ef,baset[flat(fi)][:,fidx])
FU=np.linalg.solve(FJ,mm(ef,base[flat(fi)]))
FUT=np.linalg.solve(FJ,mm(ef,baset[flat(fi)])-mm(FJT,FU))
HT=baset-mm(baset[:,fidx],FU)-mm(base[:,fidx],FUT)
basett=np.fft.ifftn(outTT,axes=(0,1,2)).reshape(V,6,12,len(didx)).transpose(1,0,2,3).reshape(nv,len(didx))
FJTT=mm(ef,basett[flat(fi)][:,fidx])
FUTT=np.linalg.solve(FJ,mm(ef,basett[flat(fi)])-mm(FJTT,FU)-2*mm(FJT,FUT))
HTT=basett-mm(basett[:,fidx],FU)-2*mm(baset[:,fidx],FUT)-mm(base[:,fidx],FUTT)
FlogT=np.trace(np.linalg.solve(FJ,FJT)).real/2
"""
s=s.replace('$TANGENT$',tan).split('# Full endpoint cross geometry')[0]
# Independent actual sparse residual and sensible per-coordinate rounding.
rr=Path('e07_s3_directed.py').read_text()
rf=rr[rr.index('def residual'):rr.index('Nfix=2**60')].replace('return 1.1e-11','return rms').replace('np.max(np.abs(X.real))<.25 and np.max(np.abs(X.imag))<.25','np.max(np.abs(X.real))<1 and np.max(np.abs(X.imag))<1').replace('assert rms<2e-14','assert rms<1e-13')
exec('import numpy as np\n'+rf)
s=s.replace('from e07_s3_directed import residual','')
exec(s)
trs=[]
for j in range(len(sites)):
 vv=slice(12*j,12*j+12)
 trs.append(residual(HT[:,vv].reshape(1296,4,3,12),ro,geo,PP,0.,-H[:,vv].reshape(1296,4,3,12)))
normHT=np.linalg.norm(HT)
rawT=np.linalg.norm(trs)
base_receipt=json.loads(Path(f'e07_native_kl_residual_budget_tight_{case}.json').read_text())
radH=F(base_receipt['true_column_Frobenius_error'])
u=F(1,2**53); gamma20=20*u/(1-20*u)
radHT=F('2.73')*(F(str(rawT))+F('3e-15')+gamma20*((4+8*F('1.733'))*(F(str(normHT))+F('1e-12'))+F('5.2'))+radH)
assert radHT<F('1e-11')
# No-defect homogeneous original reference residual, required only for fixed
# t5 relative defect logarithmic derivative (not for signed Wick tangent).
ns0={}
exec(Path('e07_s3_directed.py').read_text().split('def residual')[0].replace('geo[0][:,0]==2',f'geo[0][:,0]=={case}'),ns0)
rref,_=ns0['exact_tables'](0,geo)
# exact_tables has an identity q at j=0, so its seam field remains the genuine AP reference.
rbb=[]; rtt=[]
for j in range(len(sites)):
 vv=slice(12*j,12*j+12)
 dst=np.zeros((nv,12),complex); dst[12*sites[j]:12*sites[j]+12]=np.eye(12)
 rbb.append(residual(base[:,vv].reshape(1296,4,3,12),rref,geo,PP,0.,dst.reshape(1296,4,3,12)))
 rtt.append(residual(baset[:,vv].reshape(1296,4,3,12),rref,geo,PP,0.,-base[:,vv].reshape(1296,4,3,12)))
assert np.linalg.norm(rbb)<2e-14 and np.linalg.norm(rtt)<2e-14
assert np.linalg.norm(base)<6 and np.linalg.norm(baset)<8
rr0=F('2.73')*(F('2e-14')+gamma20*((4+8*F('1.733'))*6+18))
rr1=F('2.73')*(F('2e-14')+gamma20*((4+8*F('1.733'))*8+6)+rr0)
ttres=[]
for j in range(len(sites)):
 vv=slice(12*j,12*j+12)
 ttres.append(residual(HTT[:,vv].reshape(1296,4,3,12),ro,geo,PP,0.,-2*HT[:,vv].reshape(1296,4,3,12)))
assert np.linalg.norm(ttres)<3e-14 and np.linalg.norm(HTT)<11
radHTT=F('2.73')*(F('3e-14')+gamma20*((4+8*F('1.733'))*11+12)+2*radHT)
assert radHTT<F('2e-11')
print('original second mass tangent Frobenius residual error',float(radHTT),flush=True)
print('original plain AP reference radius',float(rr0),float(rr1),flush=True)
print('direct original tangent residual',case,float(normHT),float(rawT),float(radHT),flush=True)
# Load original compressed chart code with cached selected-column reconstruct.
a=Path('e07_quiet_kl_joint_moment.py').read_text().split('from scipy.linalg.blas import zgemm')[0]
start="from pathlib import Path\n"
a=a[a.index("s=Path("):]
a=a.replace("e07_quiet_kl_den_ports.py", "e07_quiet_kl_den_ports.py")
# Drop duplicate H reconstruct inside e native source, but keep its verified
# literal support/transition definitions (starts after executable prefix).
prefix=Path('e07_quiet_kl_den_ports.py').read_text().replace('e07_quiet_kl_den_port_','e07_second_m_den_port_')
prefix=prefix[prefix.index('# Full endpoint cross geometry'):]
ns1=Path('e07_angle_num_ports.py').read_text().split('# Nonflat frozen 9-coordinate')[0]
ns1=ns1[ns1.index('from wilson_gauge import curvature'):]
ns1=ns1.replace('e07_angle_num_ports_{case}.json','e07_kl_mass_second_ports_{case}.json')
ns2=Path('e07_full_e_native.py').read_text().split('vv=[];ws=[];zs=[]')[0]
ns2=ns2[ns2.index('import mpmath as mp'):]
ns3=Path('e07_full_e_plus_r.py').read_text().split('# Genuine signed source variation')[0]
ns3='# Whole physical r='+ns3.split('# Whole physical r=')[1]
tail=a[a.index("LL=block_diag"):]
tail=tail[:tail.index('ii=')]
exec(prefix+chr(10)+ns1+chr(10)+ns2+chr(10)+ns3+chr(10)+"LK=block_diag(*[bas(PP[6+h])for h in (0,1)])\nRK=block_diag(*[bas(PP[6+h])for h in (1,0)])\n"+tail)
def getH(H,s,t):return H[flat(s)][:,[list(didx).index(z)for z in flat(t)]]
from scipy.linalg import block_diag
ss0=Zi+Ki+Li
UL=block_diag(U10,RK.conj().T,RL.conj().T); LLfull=block_diag(L10,LK,LL)
Z=mm(mm(UL,getH(H,ss0,ss0)),LLfull)
ZT=mm(mm(UL,getH(HT,ss0,ss0)),LLfull)
B=mm(mm(UL,getH(H,ss0,[o])),S)
BT=mm(mm(UL,getH(HT,ss0,[o])),S)
# A real nonflat joint quadrature row, incl. both k,l and distinct p/r, e.
p0,r0,az0=(13,24,127) if len(sys.argv)<6 else tuple(map(int,sys.argv[3:6]))
zp,zr=rn[p0][0],rn[r0][0]
ee=Econst.copy()
for j,v in es[az0][1].items():ee[spl[j],spl[j]]=v
def proj(j,z):return mm(mm(LT10[spl[j],24*j:24*(j+1)],Ea(3,I,z)),R10[24*j:24*(j+1),spl[j]])
pi=active.index(p);ri=active.index(r)
ee[spl[pi],spl[pi]]=proj(pi,zp);ee[spl[ri],spl[ri]]=proj(ri,zr)
ss=.0988278766137789
ak=np.r_[np.sqrt(1-ss),ys[1]*np.sqrt(ss)];al=np.r_[np.sqrt(1-ss),ys[9]*np.sqrt(ss)]
EJ=block_diag(ee,mm(mm(LK.conj().T,Ea(3,I,ak)),RK),mm(mm(LL.conj().T,Ea(3,I,al)),RL))
Yold=src(zp,zr)
G0h=HT.reshape(1296,4,3,len(didx))
YTold=src(zp,zr)
Y=mm(Yold[:,ids(ss0)],LLfull); YT=mm(YTold[:,ids(ss0)],LLfull)
b=mm(Yold[:,srci],S); bt=mm(YTold[:,srci],S)
J=np.eye(144)+mm(EJ,Z); JT=mm(EJ,ZT)
V=np.linalg.solve(J,np.c_[mm(EJ,B),JT]); x=V[:,:4];ld=V[:,4:]
xt=np.linalg.solve(J,mm(EJ,BT)-mm(JT,x))
assert np.linalg.norm(mm(J,V)-np.c_[mm(EJ,B),JT])<1e-13
assert np.linalg.norm(mm(J,xt)-mm(EJ,BT)+mm(JT,x))<1e-13
draw=lambda x:np.trace(mm(A.G[0],x)).real
g=draw(b-mm(Y,x)); gp=draw(bt-mm(YT,x)-mm(Y,xt)); ell=FlogT+np.trace(ld).real/2
print('native original measured g,gprime,log-densityprime, (Pg)prime/P',case,g,gp,ell,gp+ell*g,flush=True)
Path(f'e07_kl_mass_second_scope_tangent_{case}.json').write_text(json.dumps(dict(sheet=case,p_atom=p0,r_atom=r0,e_atom=az0,k_n=1,l_n=9,g=g,gprime=gp,ellprime=ell,weighted_source_score=gp+ell*g,true_HT_error=str(radHT),reference_error=str(rr0),reference_tangent_error=str(rr1)),indent=2))
if __import__('os').environ.get('SUSY_SCREEN_BOUND'):
 import time
 startx=time.perf_counter(); QG=H.reshape(1296,4,3,len(didx));QGT=HT.reshape(1296,4,3,len(didx))
 caproot=[]
 for HH in (QG,QGT,HTT.reshape(1296,4,3,len(didx))):
  G0h=HH; i0s=src(I,I)
  pr1=[src(pf,I)-i0s for pf,_ in rn]; pr2=[src(I,rq)for rq,_ in rn]
  vY=vg=0.
  for a0 in pr1:
   yp1=np.array([a0+b0 for b0 in pr2])
   Fy=np.einsum('...ij,jk->...ik',yp1[:,:,ids(ss0)],LLfull,optimize=False)
   yg=np.einsum('ij,ajk,ki->a',A.G[0],yp1[:,:,srci],S,optimize=False)
   vY=max(vY,float(np.max(np.linalg.norm(Fy.reshape(len(rn),-1),axis=1))))
   vg=max(vg,float(max(abs(yg))))
  caproot.append((vY,vg))
 traces=[]
 trdisc=lambda X:float(np.trace(X).real)
 def lt(j,E):return trdisc(mm(E,ZT[12*j:12*(j+1),12*j:12*(j+1)]))
 # Exact partition of first tangent trace by actual allowed atom groups.
 fix=sum(lt(j,Econst[spl[j],spl[j]])for j in range(10) if j not in (i0,9,pi,ri))
 dec=[(lt(i0,ds[i0])+lt(9,ds[9]))for _,ds in es]
 epd=[lt(pi,proj(pi,zz))for zz,_ in rn];erd=[lt(ri,proj(ri,zz))for zz,_ in rn]
 qsd=np.r_[I[None,:],np.c_[np.full(12,np.sqrt(1-ss)),ys*np.sqrt(ss)]]
 epk=[lt(10,mm(mm(LK.conj().T,Ea(3,I,zz)),RK))for zz in qsd]
 epl=[lt(11,mm(mm(LL.conj().T,Ea(3,I,zz)),RL))for zz in qsd]
 Ld=[fix+sum(f(x)for x in (dec,epd,erd,epk,epl)) for f in (min,max)]
 ZTT=mm(mm(UL,getH(HTT,ss0,ss0)),LLfull)
 BTT=mm(mm(UL,getH(HTT,ss0,[o])),S)
 d=dict(Htt_error=str(radHTT),Hnorm_f=float(np.linalg.norm(H)),Htnorm_f=float(np.linalg.norm(HT)),Httnorm_f=float(np.linalg.norm(HTT)),ZttF=float(np.linalg.norm(ZTT)),BttF=float(np.linalg.norm(BTT)),case=case,Y_and_base_g=caproot,linear_trace_range=Ld,defect_log_tangent=FlogT,Z2=float(np.linalg.norm(Z,ord=2)),Zt2=float(np.linalg.norm(ZT,ord=2)),ZF=float(np.linalg.norm(Z)),ZtF=float(np.linalg.norm(ZT)),Bf=float(np.linalg.norm(B)),Btf=float(np.linalg.norm(BT)),H_error=str(radH),Ht_error=str(radHT),seconds=time.perf_counter()-startx)
 Path(f'e07_kl_mass_second_scope_caps_{case}.json').write_text(json.dumps(d,indent=2))
 print('actual all-node affine global source caps',d,flush=True)
 raise SystemExit(0)
if __import__('os').environ.get('SUSY_SCAN_P'):
 raw=[]
 QG=H.reshape(1296,4,3,len(didx));QGT=HT.reshape(1296,4,3,len(didx))
 for pt in range(36):
  zp=rn[pt][0]; Ec=EJ.copy(); Ec[spl[pi],spl[pi]]=proj(pi,zp)
  G0h=QG; ypval=src(zp,zr)
  G0h=QGT; yt=src(zp,zr)
  yy0=mm(ypval[:,srci],S); yy1=mm(yt[:,srci],S)
  ym0=mm(ypval[:,ids(ss0)],LLfull); ym1=mm(yt[:,ids(ss0)],LLfull)
  jt=np.eye(144)+mm(Ec,Z); jtm=mm(Ec,ZT)
  dm0=np.linalg.solve(jt,mm(Ec,B));dm1=np.linalg.solve(jt,mm(Ec,BT)-mm(jtm,dm0))
  gg=draw(yy0-mm(ym0,dm0))
  gg_m=draw(yy1-mm(ym1,dm0)-mm(ym0,dm1))
  raw.append((pt,gg,gg_m))
 print('actual p-neighbor source tangent scan',case,raw,flush=True)
 raise SystemExit(0)
# Exact left tangent q(theta)=exp(theta n) w* e, fixed actual e. 
# The 3×3 adjoint derivative is 2[n]_x Ad(q), before signed native AP ports.
z=zs[az0]; qz=qmul(W0,z)
Pd=lambda x:mm(mm(LT10[spl[i0],24*i0:24*(i0+1)],x),R10[24*i0:24*(i0+1),spl[i0]])
Jinv=np.linalg.solve(J,np.eye(144))
assert np.max(abs(mm(J,Jinv)-np.eye(144)))<4e-15
rows=[]
for ai,n in enumerate(np.eye(3)):
 nmat=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]])
 Dw=np.zeros_like(EJ);Dw[spl[i0],spl[i0]]=Pd(-E(0,2*mm(nmat,A.adjoint(qz))))
 Jw=mm(Dw,Z);Jwm=mm(Dw,ZT)
 xw=np.linalg.solve(J,mm(Dw,B)-mm(Jw,x))
 xwm=np.linalg.solve(J,mm(Dw,BT)-mm(Jwm,x)-mm(Jw,xt)-mm(JT,xw))
 assert np.linalg.norm(mm(J,xw)-(mm(Dw,B)-mm(Jw,x)))<1e-14
 assert np.linalg.norm(mm(J,xwm)-(mm(Dw,BT)-mm(Jwm,x)-mm(Jw,xt)-mm(JT,xw)))<1e-14
 Gw=-draw(mm(Y,xw)); Gwm=-draw(mm(YT,xw)+mm(Y,xwm))
 lw=np.trace(mm(Jinv,Jw)).real/2
 lwm=np.trace(mm(Jinv,Jwm)-mm(mm(ld,Jinv),Jw)).real/2
 wet=Gwm+gp*lw+Gw*ell+g*lwm+g*lw*ell
 # Original unordered-place but ordered-link Wilson word read. The marked
 # w plaquette itself is deliberately excluded from Fwords; its physical
 # repair factor remains outside this raw local derivative.
 dqz=qmul(np.r_[0.,n],qz)
 def pla_w(w):
  v=I.copy()
  for j,ed in enumerate(w):
   h=dqz if ed==q else z if ed==e else nd[ed] if ed in nd else basef(ed)
   v=qmul(v,h if j<2 else h*Fconj)
  return v[0]
 wilson_w=8*sum(pla_w(w) for w in Fwords if q in w)
 assert abs(wilson_w)<40

 # Independent literal quaternion rotation centered-difference replay of g_m
 # and log-density-m, not used as the directed numerator.
 hs=2e-4; alt=[]
 for h in (-hs,hs):
  qq=qmul(np.r_[np.cos(h),np.sin(h)*n],qz)
  Ec=EJ.copy();Ec[spl[i0],spl[i0]]=Pd(Ea(0,I,qq))
  JJ=np.eye(144)+mm(Ec,Z);JJT=mm(Ec,ZT)
  VV=np.linalg.solve(JJ,np.c_[mm(Ec,B),JJT])
  xx=VV[:,:4];xxt=np.linalg.solve(JJ,mm(Ec,BT)-mm(JJT,xx))
  alt.append((draw(bt-mm(YT,xx)-mm(Y,xxt)),FlogT+np.trace(VV[:,4:]).real/2))
 fd=(np.array(alt[1])-alt[0])/(2*hs)
 assert abs(fd[0]-Gwm)<2e-11 and abs(fd[1]-lwm)<2e-8
 rows.append(dict(axis=ai,wilson_spectator_w=wilson_w,Pg_wm_with_wilson_over_P=wet+wilson_w*(gp+g*ell),g_w=Gw,g_wm=Gwm,ell_w=lw,ell_wm=lwm,Pg_wm_over_P=wet,check_centered_fd=fd.tolist(),Jw_Frob=float(np.linalg.norm(Jw)),Jwm_Frob=float(np.linalg.norm(Jwm)),x_Frob=float(np.linalg.norm(x)),xm_Frob=float(np.linalg.norm(xt)),xw_Frob=float(np.linalg.norm(xw)),xwm_Frob=float(np.linalg.norm(xwm))))
 print('actual physical w,m mixed tangent',case,rows[-1],flush=True)
Path(f'e07_kl_mass_w_cap_ports_{case}.json').write_text(json.dumps(dict(sheet=case,p_atom=p0,r_atom=r0,e_atom=az0,k_n=1,l_n=9,g=g,g_m=gp,ell_m=ell,rows=rows,w_center=W0.tolist(),true_H_error=str(radH),true_HT_error=str(radHT),YT_norm=float(np.linalg.norm(YT)),Y_norm=float(np.linalg.norm(Y)),Jm_norm=float(np.linalg.norm(JT)),Z_F=float(np.linalg.norm(Z)),Z_m_F=float(np.linalg.norm(ZT)),B_F=float(np.linalg.norm(B)),B_m_F=float(np.linalg.norm(BT))),indent=2))
