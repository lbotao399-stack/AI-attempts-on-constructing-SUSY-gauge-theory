from pathlib import Path
# Build original selected 300 native RHS at zero and their true mass derivative,
# holding the literal quaternion chart and original gauge source fixed.
s=Path('e07_quiet_kl_den_ports.py').read_text().replace('e07_quiet_kl_den_port_','e07_whole_er_new_den_port_')
s=s.replace('out=np.zeros(','out=np.zeros(') # unchanged dimensions
s=s.replace('for k in product(range(6),repeat=3):','outT=np.zeros_like(out)\nfor k in product(range(6),repeat=3):',1)
s=s.replace(' out[k]=np.linalg.solve(mat,rhs)*np.repeat(pht,12)',' W0s=np.linalg.solve(mat,rhs)\n out[k]=W0s*np.repeat(pht,12)\n outT[k]=-np.linalg.solve(mat,W0s)*np.repeat(pht,12)')
s=s.replace('ns={}','$TANGENT$\nns={}',1)
tan="""
baset=np.fft.ifftn(outT,axes=(0,1,2)).reshape(V,6,12,len(didx)).transpose(1,0,2,3).reshape(nv,len(didx))
FJ=np.eye(24)+mm(ef,base[flat(fi)][:,fidx])
FJT=mm(ef,baset[flat(fi)][:,fidx])
FU=np.linalg.solve(FJ,mm(ef,base[flat(fi)]))
FUT=np.linalg.solve(FJ,mm(ef,baset[flat(fi)])-mm(FJT,FU))
HT=baset-mm(baset[:,fidx],FU)-mm(base[:,fidx],FUT)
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
print('original plain AP reference radius',float(rr0),float(rr1),flush=True)
print('direct original tangent residual',case,float(normHT),float(rawT),float(radHT),flush=True)
# Load original compressed chart code with cached selected-column reconstruct.
a=Path('e07_quiet_kl_joint_moment.py').read_text().split('from scipy.linalg.blas import zgemm')[0]
start="from pathlib import Path\n"
a=a[a.index("s=Path("):]
a=a.replace("e07_quiet_kl_den_ports.py", "e07_quiet_kl_den_ports.py")
# Drop duplicate H reconstruct inside e native source, but keep its verified
# literal support/transition definitions (starts after executable prefix).
prefix=Path('e07_quiet_kl_den_ports.py').read_text().replace('e07_quiet_kl_den_port_','e07_whole_er_new_den_port_')
prefix=prefix[prefix.index('# Full endpoint cross geometry'):]
ns1=Path('e07_angle_num_ports.py').read_text().split('# Nonflat frozen 9-coordinate')[0]
ns1=ns1[ns1.index('from wilson_gauge import curvature'):]
ns1=ns1.replace('e07_angle_num_ports_{case}.json','e07_kl_mass_full_er_ports_{case}.json')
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
Path(f'e07_kl_mass_full_er_tangent_{case}.json').write_text(json.dumps(dict(sheet=case,p_atom=p0,r_atom=r0,e_atom=az0,k_n=1,l_n=9,g=g,gprime=gp,ellprime=ell,weighted_source_score=gp+ell*g,true_HT_error=str(radHT),reference_error=str(rr0),reference_tangent_error=str(rr1)),indent=2))

# Whole physical e and r. Actual fixed p13,k1,l9.
from scipy.linalg.blas import zgemm
mmfast=lambda z,y:zgemm(1.,z,y)
bm=lambda z,y:np.einsum('...ij,...jk->...ik',z,y,optimize=False)
tr=lambda x:np.einsum('ij,...ji->...',A.G[0],x,optimize=False).real
I144=np.eye(144);I12=np.eye(12)
RR=spl[ri];re=np.array([proj(ri,r)for r,_ in rn]);rw=np.array([w for _,w in rn])
# True r source varies affinely; precompute independently for H and H_m.
G0h=H.reshape(1296,4,3,len(didx))
u0=np.array([src(zp,r)for r,_ in rn])
G0h=HT.reshape(1296,4,3,len(didx))
u1=np.array([src(zp,r)for r,_ in rn])
yy=bm(u0[:,:,ids(ss0)],LLfull); yt=bm(u1[:,:,ids(ss0)],LLfull)
bb=bm(u0[:,:,srci],S);bt0=bm(u1[:,:,srci],S)
fix=EJ.copy();fix[RR,RR]=0
rhs=np.c_[B,Z[:,RR]];rhsm=np.c_[BT,ZT[:,RR]]
out=np.zeros(4);ab=np.zeros(4);mxg=[0.,0.,0.]; raw=[]; import time
t0=time.perf_counter()
for j,(we,dj) in enumerate(es):
 for k,E in dj.items():fix[spl[k],spl[k]]=E
 J=I144+mmfast(fix,Z);Jm=mmfast(fix,ZT)
 v=np.c_[mmfast(fix,rhs),Jm];x=np.linalg.solve(J,v)
 t=x[:,:16]; xi=x[:,16:]; tm0=mmfast(fix,rhsm)-mmfast(Jm,t);tm=np.linalg.solve(J,tm0)
 assert max(np.max(abs(mmfast(J,x)-v)),np.max(abs(mmfast(J,tm)-tm0)))<1e-14
 K0=Z[RR,RR]-mmfast(Z[RR,:],t[:,4:])
 K1=ZT[RR,RR]-mmfast(ZT[RR,:],t[:,4:])-mmfast(Z[RR,:],tm[:,4:])
 R0=B[RR]-mmfast(Z[RR,:],t[:,:4]); R1=BT[RR]-mmfast(ZT[RR,:],t[:,:4])-mmfast(Z[RR,:],tm[:,:4])
 L0=yy[:,:,RR]-bm(yy,t[:,4:]);L1=yt[:,:,RR]-bm(yt,t[:,4:])-bm(yy,tm[:,4:])
 g0=bb-bm(yy,t[:,:4]); gm0=bt0-bm(yt,t[:,:4])-bm(yy,tm[:,:4])
 kJ=I12+bm(re,K0); kJm=bm(re,K1)
 v2=np.concatenate((bm(re,R0),kJm),axis=2)
 x2=np.linalg.solve(kJ,v2); x20=x2[:,:,:4]; xl=x2[:,:,4:]
 v2m=bm(re,R1)-bm(kJm,x20);x2m=np.linalg.solve(kJ,v2m)
 assert max(np.max(abs(bm(kJ,x2)-v2)),np.max(abs(bm(kJ,x2m)-v2m)))<1e-14
 g=tr(g0-bm(L0,x20)); gm=tr(gm0-bm(L1,x20)-bm(L0,x2m))
 l=FlogT+np.trace(xi).real/2+np.trace(xl,axis1=1,axis2=2).real/2
 U,Df=np.linalg.qr(J); rp=np.diag(Df); qg=np.sqrt(np.sqrt(np.prod(rp.real**2+rp.imag**2)))
 Qk,Dk=np.linalg.qr(kJ); vals=np.diagonal(Dk,axis1=1,axis2=2)
 assert np.linalg.norm(mmfast(U,Df)-J)<5e-14 and np.linalg.norm(mmfast(U.conj().T,U)-I144)<8e-14
 assert np.max(abs(bm(Qk,Dk)-kJ))<1e-14
 P=qg*np.sqrt(np.sqrt(np.prod(vals.real**2+vals.imag**2,axis=1)))
 assert np.min(P)>.8 and np.max(P)<1.2
 if j in (0,19,127,274):
  at=(3*j+13)%36; EE=fix.copy(); EE[RR,RR]=re[at]
  jj=I144+mmfast(EE,Z);jjm=mmfast(EE,ZT)
  xx=np.linalg.solve(jj,np.c_[mmfast(EE,B),jjm]); xxt=np.linalg.solve(jj,mmfast(EE,BT)-mmfast(jjm,xx[:,:4]))
  gg=tr(bb[at]-mmfast(yy[at],xx[:,:4]))
  ggm=tr(bt0[at]-mmfast(yt[at],xx[:,:4])-mmfast(yy[at],xxt))
  l1=FlogT+np.trace(xx[:,4:]).real/2
  assert abs(gg-g[at])<2e-13 and abs(ggm-gm[at])<2e-13 and abs(l1-l[at])<2e-13
 summary=np.stack([P,P*g,P*l,P*(gm+g*l)],axis=1)
 out+=we*np.einsum('a,ab->b',rw,summary,optimize=False);ab+=we*np.einsum('a,ab->b',rw,abs(summary),optimize=False)
 for n,vv in enumerate((g,gm,l)):mxg[n]=max(mxg[n],float(max(abs(vv))))
 raw.append([float(we),*[float(x)for x in np.einsum('a,ab->b',rw,summary,optimize=False)]])
d=dict(case=case,scope='full e and r Haar, original native w-center; p13 k1 l9 fixed',count=275*36,tot=out.tolist(),abs_tot=ab.tolist(),max_g_gm_l=mxg,source_caps=[float(np.linalg.norm(yy.reshape(36,-1),axis=1).max()),float(np.linalg.norm(yt.reshape(36,-1),axis=1).max())],elapsed=time.perf_counter()-t0,by_e=raw)
Path(f'e07_kl_mass_full_e_r_{case}.json').write_text(json.dumps(d,indent=2))
print('native true whole e and r',case,out,mxg,d['elapsed'],flush=True)
