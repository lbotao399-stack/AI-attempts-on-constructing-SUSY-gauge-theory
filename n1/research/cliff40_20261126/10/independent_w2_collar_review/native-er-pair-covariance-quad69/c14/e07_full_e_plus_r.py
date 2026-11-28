from pathlib import Path
ss=Path('e07_full_e_native.py').read_text()
ss=ss.replace('e07_full_e_num_ports_', 'e07_full_e_rsetup_num_ports_')
exec(ss.split("vv=[];ws=[];zs=[]")[0])
# Whole physical r=U3(4,3,0,0) under original h48 positive Haar tilt.
# Positive 3 radial Gauss × 12 icosahedral angular degree5.
from wilson_gauge import staple
x=uu.copy()
R0=site(r[0])
rv=staple(x,geo[1],geo[2],np.array([R0]),3)[0]
assert np.max(abs(rv-[6,0,0,0]))<1e-15
for w in Fwords:
 assert r not in w
assert q!=r and e!=r and r in active
# check exactly six literal incident old r paths, no second active read.
rwords=[]
for xx in product(range(6),repeat=4):
 v=site(xx)
 for a0 in range(4):
  for b0 in range(a0+1,4):
   ya=tuple(geo[0][geo[1][v,a0]]); yb=tuple(geo[0][geo[1][v,b0]])
   w=[(xx,a0),(ya,b0),(yb,a0),(xx,b0)]
   if r in w:rwords.append(w)
assert len(rwords)==6 and all(len(set(w)&set(active+[e]))==1 for w in rwords)
hnrho=mp.mpf(48)
def bb2(n):
 z=(hnrho/2)**n/mp.factorial(n);s=z
 for j in range(1,220):z*=hnrho**2/(4*j*(j+n));s+=z
 assert z/s<mp.mpf('1e-150')
 return s
bc2=[bb2(j)for j in range(8)]; mr=[]; aP=[F(1)]
for h in range(6):
 mr.append(hnrho**h*sum(mp.mpf(v.numerator)/v.denominator*(j+1)*bc2[j+1]/bc2[1]for j,v in enumerate(aP)))
 aP=nextp(aP)
h3=mp.lu_solve(mp.matrix([[mr[i+j]for j in range(3)]for i in range(3)]),mp.matrix([-mr[i+3]for i in range(3)]))
rv0=np.sort(np.roots([1]+list(map(float,h3))[::-1]).real)
rnode=[mp.findroot(lambda x: x**3+sum(h3[k]*x**k for k in range(3)),(z-.01,z+.01),tol=mp.mpf('1e-77'))for z in rv0]
rweight=mp.lu_solve(mp.matrix([[v**k for v in rnode]for k in range(3)]),mp.matrix(mr[:3]))
assert min(rweight)>0 and min(rnode)>0 and max(rnode)<96
rnf=[F(mp.nstr(v,75))for v in rnode]; rwf=[F(mp.nstr(v,75))for v in rweight]; rmf=[F(mp.nstr(v,75))for v in mr]
mrerr=max(abs(sum(w*x**j for x,w in zip(rnf,rwf))-z)for j,z in enumerate(rmf)); assert mrerr<F('1e-65')
ys=[];phi=(1+np.sqrt(5))/2
for u,v in product((-1.,1.),repeat=2):
 for j in range(3):ys.append(np.roll([0.,u,v*phi],j)/np.sqrt(1+phi*phi))
ys=np.array(ys); assert len(ys)==12 and np.max(abs(np.mean(ys**4,axis=0)-.2))<1e-15
rn=[]
for y,rw0 in zip(rnode,rweight):
 t=1-float(y/48)
 for u in ys:rn.append((np.r_[t,u*np.sqrt(1-t*t)],float(rw0)/12))
# Actual e nodes unchanged; precompute their two physical port insertions.
zs=[]; es=[]
for y,w in zip(rx,rw):
 x=1-float(y/rho)
 for u,ww in zip(Uang,Wang):
  for k in range(11):
   z=node(x,u,2*np.pi*k/11)
   vv={}
   for i,zz in [(i0,qmul(W0,z)),(9,z)]:
    s=spl[i];EE=Ea(0,I,zz)
    xl=LT10[s,24*i:24*(i+1)];xr=R10[24*i:24*(i+1),s]
    vv[i]=mm(mm(xl,EE),xr)
    assert np.max(np.abs(mm(mm(xl.conj().T,vv[i]),xr.conj().T)-EE))<1e-14
   zs.append(z); es.append((float(w)*ww/22, vv))
assert len(es)==275 and abs(sum(e[0]for e in es)-1)<1e-14
GG=A.G[0]; ri=active.index(r); rr=spl[ri]; nz=np.array(zs)
from scipy.linalg.blas import zgemm
def lpfast(M):
 X,R0=np.linalg.qr(M)
 assert np.max(np.abs(zgemm(1.,X,R0)-M))<1e-13 and np.min(np.abs(np.diag(R0)))>.5
 return np.sum(np.log(np.abs(np.diag(R0))))/2

# Genuine signed source variation in r occurs linearly. Recompute covariance
# at every true r; angular e×r polynomial supports then integrate exactly.
out=np.zeros(2); qe=np.zeros(4); rv_m=np.zeros(4); rows=[]; ymax=0.; Lmax=0.; g0max=0.; Pmmax=0.; Qmmax=0.
for j,(z,rw0) in enumerate(rn):
    F0Y=src(nd[p],z); LL10=mm(F0Y[:,ids(Zi)],L10); R10S=mm(mm(U10,get(Zi,[o])),S); SY=mm(F0Y[:,srci],S)
    g0=abs(float(np.trace(mm(GG,SY)).real)); g0max=max(g0max,g0)
    lf=np.linalg.norm(LL10);Lmax=max(Lmax,lf)
    # actual nodal signed D4 row norm for directed source enclosure
    ff=uu.copy()
    ff[site(p[0]),p[1]]=nd[p]; ff[site(r[0]),r[1]]=z
    fc,_=curvature(ff,geo); yl=[]
    for tt,bb in zip(srcxx,yy):
     LL=np.einsum('xpi,pab,bc->xaic',fc[bb]-fc[tt],A.B,A.G[0]).transpose(1,0,3,2).reshape(4,-1)
     yl.append(np.linalg.norm(LL))
    ymax=max(ymax,sum(yl))
    Uc=Econst.copy()
    ex=Ea(3,I,z)
    xl=LT10[rr,24*ri:24*(ri+1)]; xr=R10[24*ri:24*(ri+1),rr]
    Uc[rr,rr]=mm(mm(xl,ex),xr)
    assert np.max(abs(mm(mm(xl.conj().T,Uc[rr,rr]),xr.conj().T)-ex))<1e-14
    vv=[]
    for f,mats in es:
     for k,m in mats.items():Uc[spl[k],spl[k]]=m
     J=I120.astype(complex); K=R10S.copy()
     for ss in spl:
      J[ss]+=mm(Uc[ss,ss],Z10[ss]); K[ss]=mm(Uc[ss,ss],R10S[ss])
     w=np.linalg.solve(J,K)
     assert np.linalg.norm(mm(J,w)-K)<2e-16 and np.linalg.norm(w)<.0007
     gg=np.trace(mm(GG,SY-mm(LL10,w))).real; Pf=np.exp(lpfast(J))
     assert abs(gg)<1e-5 and .5<Pf<1.1
     Pmmax=max(Pmmax,Pf);Qmmax=max(Qmmax,abs(gg*Pf))
     vv.append([f*gg*Pf,f*Pf])
    vv=np.array(vv)
    xx=vv.sum(axis=0); out+=rw0*xx; qe+=rw0*np.einsum('i,ij->j',vv[:,0],nz,optimize=False)
    rows.append([float(rw0),float(xx[0]),float(xx[1]),float(lf),g0])
    if j%4==3:print('whole r sector',case,j+1,'Q/P',out,'left row max',Lmax,'Y max',ymax,flush=True)
# Global raw physical scale differs from fixed r by replacing exp48(r0−1) with true h48.
olden=json.loads(Path(f'e07_full_e_native_{case}.json').read_text())
h48=mp.exp(-48)*2*bc2[1]/48
nc=mp.mpf(olden['physical_common_weight'])*h48/mp.exp(48*mp.mpf(str(nd[r][0]-1)))
print('JOINT COMPLETE',case,len(rn)*len(es),'Q,P',out,'Qe',qe,'min tilt mass',float(h48),'common raw factor',float(nc),flush=True)
zz=dict(case=case,rows=rows,Q=str(float(out[0])),P=str(float(out[1])),Qe=qe.tolist(),Ymax=float(ymax),maxL=float(Lmax),Rnorm=float(np.linalg.norm(R10S)),max_gbase=float(g0max),maxQ=float(Qmmax),maxP=float(Pmmax),raw_common=mp.nstr(nc,52),h48=mp.nstr(h48,52),r_radial_nodes=list(map(str,rnf)),r_radial_weights=list(map(str,rwf)),r_radial_moments=list(map(str,rmf)))
Path(f'e07_full_e_plus_r_{case}.json').write_text(json.dumps(zz,indent=2))
