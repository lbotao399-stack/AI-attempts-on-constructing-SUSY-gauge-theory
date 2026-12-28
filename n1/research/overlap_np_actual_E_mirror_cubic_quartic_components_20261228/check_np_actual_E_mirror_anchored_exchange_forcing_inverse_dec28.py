"""Directed actual first-Wilson-step anchored exchange forcing fixture; full gauge check and 4x4 quotient solve. Not symmetric direct moment sum or selected h_E."""
"""Directed true-cover symmetric anchored E-mirror stationary cubic moment fixture; not physical selected finite periodic affine state."""
import itertools, math, sys, numpy as np
L=3;J=6;kap_num=kap_den=1
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
assert n%2==0
down=lambda x: np.nextafter(x,-np.inf)
up=lambda x: np.nextafter(x,np.inf)
I=lambda x:(np.asarray(x,dtype=np.float64),np.asarray(x,dtype=np.float64))
def A(a,b):return down(a[0]+b[0]),up(a[1]+b[1])
def N(a):return -a[1],-a[0]
def S(a,b):return A(a,N(b))
def M(a,b):
    p=a[0]*b[0];q=a[0]*b[1];r=a[1]*b[0];s=a[1]*b[1]
    return down(np.minimum(np.minimum(p,q),np.minimum(r,s))),up(np.maximum(np.maximum(p,q),np.maximum(r,s)))
def D(a,b):
    if np.any((b[0]<=0)&(b[1]>=0)):raise ValueError("zero-containing denominator")
    return M(a,(down(1/b[1]),up(1/b[0])))
def sq(a):
    p=a[0]*a[0];q=a[1]*a[1]
    return np.where((a[0]<=0)&(a[1]>=0),0,np.maximum(0,down(np.minimum(p,q)))),up(np.maximum(p,q))
def pospow(a,k):
    assert np.all(a[0]>=0)
    z=I(1)
    for _ in range(k):z=M(z,a);z=(np.maximum(0,z[0]),z[1])
    return z
def stack(a,axis):return np.stack([x[0] for x in a],axis=axis),np.stack([x[1] for x in a],axis=axis)
def get(a,i):return a[0][i],a[1][i]
def isum(a,axis=None):
    # Binary64 additions: conservative gamma_n using actual number of summed
    # positions, plus subnormal absolute allowance.  No assumption of numpy's
    # pairwise summation improvement; every endpoint is already directed.
    lo,hi=a
    if axis is None: count=lo.size
    else:
        axes=(axis,) if isinstance(axis,int) else axis
        count=math.prod(lo.shape[i] for i in axes)
    gamma=up(4*count*2.0**-53)
    al=np.sum(np.abs(lo),axis=axis);ah=np.sum(np.abs(hi),axis=axis)
    el=up(up(gamma*up(al))+up(8*count*np.nextafter(0.,1.)))
    eh=up(up(gamma*up(ah))+up(8*count*np.nextafter(0.,1.)))
    return down(np.sum(lo,axis=axis)-el),up(np.sum(hi,axis=axis)+eh)
def where(mask,a,b):return np.where(mask,a[0],b[0]),np.where(mask,a[1],b[1])
def divint(a,k):return D(a,I(k))
def ataninv(k):
    u=D(I(1),I(k));v=sq(u);z=I(0);t=u
    for j in range(30):
        term=divint(t,2*j+1);z=A(z,term if j%2==0 else N(term));t=M(t,v)
    e=up(t[1]/61);return A(z,(-e,e))
PI=S(M(I(16),ataninv(5)),M(I(4),ataninv(239)))
def trig(x,cos):
    assert np.max(np.abs(x[0]))<=4 and np.max(np.abs(x[1]))<=4
    xx=sq(x);term=I(1) if cos else x;z=term
    for j in range(1,29):
        a=2*j-1 if cos else 2*j
        term=divint(M(N(term),xx),a*(a+1)); z=A(z,term)
    a=57 if cos else 58
    u=divint(M(N(term),xx),a*(a+1));e=up(np.maximum(np.abs(u[0]),np.abs(u[1])))
    return A(z,(-e,e))

from collections import defaultdict
# complex interval and dual interval helpers
cr=lambda a:(a,I(0))
ci=lambda a:(I(0),a)
def ca(a,b):return A(a[0],b[0]),A(a[1],b[1])
def cn(a):return N(a[0]),N(a[1])
def csub(a,b):return ca(a,cn(b))
def cm(a,b):return S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))
def cs(a,b):return M(a[0],b),M(a[1],b)
def cj(a):return a[0],N(a[1])
def cf(a,idx):return get(a[0],idx),get(a[1],idx)
def cwhere(mask,a,b):return where(mask,a[0],b[0]),where(mask,a[1],b[1])
def csum(a,axis=None):return isum(a[0],axis),isum(a[1],axis)
def cstack(a,axis):return stack([z[0] for z in a],axis),stack([z[1] for z in a],axis)
def cshape(a,shape):return tuple(tuple(z.reshape(shape) for z in w) for w in a)
def jc(v):return v,I(0),I(0)
def ja(a,b):return tuple(A(x,y) for x,y in zip(a,b))
def jn(a):return tuple(N(x) for x in a)
def js(a,b):return ja(a,jn(b))
def jm(a,b):return M(a[0],b[0]),A(M(a[1],b[0]),M(a[0],b[1])),A(M(a[2],b[0]),M(a[0],b[2]))
def jd(a,b):
 v=D(a[0],b[0]);return v,D(S(a[1],M(v,b[1])),b[0]),D(S(a[2],M(v,b[2])),b[0])
def jpow(a,k):
 z=jc(I(1))
 for _ in range(k):z=jm(z,a)
 return z
def jget(a,i):return tuple(get(z,i) for z in a)
def jstack(a,axis):return tuple(stack([z[j] for z in a],axis) for j in range(3))
def jsum(a,axis):return tuple(isum(z,axis) for z in a)
def jwhere(mask,a,b):return tuple(where(mask,x,y) for x,y in zip(a,b))
def jcomp(a,j):
 return jget(a,(slice(None),j))
def complex_apply(mat,c):
 # matrix shape (p,alias?,out,in), c shape (p,in,2)
 if mat[0].ndim==4:
  cc=cshape(c,(c[0][0].shape[0],1,1,4,2))
 else:cc=cshape(c,(c[0][0].shape[0],1,4,2))
 m=(mat[0][...,None],mat[1][...,None])
 return csum(cs(cc,m),axis=-2)
def powers(base,k):
 out={0:cr(I(np.ones_like(base[0][0])))}
 for j in range(1,k+1):out[j]=cm(out[j-1],base);out[-j]=cj(out[j])
 return out
def phase(pows,exponents):
 z=cr(I(1))
 for i,r in enumerate(exponents):
  if r:z=cm(z,cf(pows[int(r)],(...,i)))
 return z
# exact source rows
def cl(i,j):
 out=defaultdict(lambda:[0,0])
 A0=lambda x,k:-x[1] if k==0 else -x[2] if k==3 else 0
 for si,sj in itertools.product([-1,1],repeat=2):
  x=[0]*4;pref=0;lst=[]
  for k,s in [(i,si),(j,sj),(i,-si),(j,-sj)]:
   if s==1:
    low=x.copy();th=pref;pref+=A0(low,k);x[k]+=1
   else:
    x[k]-=1;low=x.copy();pref-=A0(low,k);th=pref
   lst.append((k,s,low,th))
  for k,s,low,th in lst:
   r=tuple(2*low[a]+int(a==k) for a in range(4));w=s*si*sj
   out[k,r][0]+=2*w;out[k,r][1]+=2*w*(2*th-pref)
 return out
def addrow(a,b,sg=1):return {k:[a.get(k,[0,0])[j]+sg*b.get(k,[0,0])[j] for j in range(2)] for k in a.keys()|b.keys()}
row=addrow(cl(0,1),cl(2,3));r2=addrow(cl(0,2),cl(1,3),-1)
assert all(v[1]==0 for v in r2.values())
row={k:[row.get(k,[0,0])[0],r2.get(k,[0,0])[0]] for k in row.keys()|r2.keys()};row={k:v for k,v in row.items() if any(v)}
def source(powers):
 Np=powers[0][0][0].shape[0];c=[[cr(I(np.zeros((Np,2)))) for i in range(4)] for r in range(3)]
 for (i,r),v in row.items():
  z=phase(powers,[-x for x in r])
  z=cs(cshape(z,(Np,1)),I(v))
  c[0][i]=ca(c[0][i],z)
  for j in [1,2]:c[j][i]=ca(c[j][i],cm(z,ci(I(-r[j]/2))))
 return [cstack(a,1) for a in c]
aliases=np.array(list(itertools.product([-1,0,1],repeat=4)))
kap=I(1)
def response(pi):
 Np=len(pi);p=M(PI,D(I(2*pi),I(n)));k=D(A((p[0][:,None,:],p[1][:,None,:]),M(I(2*aliases[None,:,:]),PI)),I(L))
 cp=trig(D(p,I(2)),True);sp=trig(D(p,I(2)),False)
 cp=where(np.abs(pi)==n//2,I(0),cp);sp=where(pi==0,I(0),sp)
 ck=trig(D(k,I(2)),True);sk=trig(D(k,I(2)),False)
 zker=(pi[:,None,:]==0)&(aliases[None,:,:]==0);sk=where(zker,I(0),sk)
 ph=M(I(2),sp);qh=M(I(2),sk)
 phj=(ph, M(cp,I(np.eye(4)[1])),M(cp,I(np.eye(4)[2])))
 qhj=(qh,M(D(ck,I(L)),I(np.eye(4)[1])),M(D(ck,I(L)),I(np.eye(4)[2])))
 phj=tuple((v[0][:,None,:],v[1][:,None,:]) for v in phj)
 ratio=jd(phj,jwhere(zker,jc(I(1)),qhj));ratio=jwhere(zker,jc(I(L)),ratio)
 cosk=trig(k,True);sink=trig(k,False)
 box=(D(A(I(1),M(I(2),cosk)),I(3)),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[1])),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[2])))
 # exact zeros of centered L-box; derivative remains nonzero but J>=4.
 box=(where((pi[:,None,:]==0)&(aliases[None,:,:]!=0),I(0),box[0]),box[1],box[2])
 bp=jc(I(1))
 for j in range(4):bp=jm(bp,jpow(jget(box,(slice(None),slice(None),j)),J))
 f=jm(ratio,tuple((z[0][:,:,None],z[1][:,:,None]) for z in bp))
 den=jsum(jm(qhj,qhj),2)
 zero=np.all(zker,axis=2);den=jwhere(zero,jc(I(1)),den)
 di=jd(jc(I(1)),den)
 G=ja(jc(kap),jd(jsum(jm(jm(f,f),tuple((z[0][:,:,None],z[1][:,:,None]) for z in di)),1),jc(I(L**4))))
 E=jd(jc(I(1)),G);phj=tuple((z[0][:,0,:],z[1][:,0,:]) for z in phj)
 Ep=jm(E,phj);rho=jsum(jm(Ep,phj),1);pz=np.all(pi==0,axis=1)
 rho=jwhere(pz,jc(I(1)),rho)
 lam=jd(Ep,tuple((z[0][:,None],z[1][:,None]) for z in rho))
 K=jstack([jstack([js(jget(E,(slice(None),i)) if i==j else jc(I(0)),jm(jget(Ep,(slice(None),i)),jget(lam,(slice(None),j)))) for j in range(4)],1) for i in range(4)],1)
 # El alias gauge distribution
 num=jm(bp,di);Z=jsum(jm(bp,num),1)
 El=jd(num,tuple((z[0][:,None],z[1][:,None]) for z in Z))
 alpha=jd(jm(f,tuple((z[0][:,:,None],z[1][:,:,None]) for z in di)),jc(I(L**4)))
 # A_l[i,j] = alpha_i K_ij + qh_i El lambda_j
 mat=jstack([jstack([ja(jm(jget(alpha,(slice(None),slice(None),i)),tuple((z[0][:,None],z[1][:,None]) for z in jget(K,(slice(None),i,j)))) ,jm(jm(jget(qhj,(slice(None),slice(None),i)),El),tuple((z[0][:,None],z[1][:,None]) for z in jget(lam,(slice(None),j))))) for j in range(4)],2) for i in range(4)],2)
 # Override harmonic exact analytic A0, derivative zero, K0 order>=2.
 target=np.zeros((Np,81,4,4));target[:,40,:,:]=np.eye(4)/L
 mat=(where(pz[:,None,None,None],I(target),mat[0]),where(pz[:,None,None,None],I(0),mat[1]),where(pz[:,None,None,None],I(0),mat[2]))
 K=tuple(where(pz[:,None,None],I(0),z) for z in K)
 # Verify full actual stationary column identity and both differentiated identities.
 for i in range(4):
  for j in range(4):
   qa=jsum(jm(jget(f,(slice(None),slice(None),i)),jget(mat,(slice(None),slice(None),i,j))),1)
   rhs=js(jc(I(1 if i==j else 0)),jget(K,(slice(None),i,j)))
   for diff in js(qa,rhs):assert np.all(diff[0]<=0) and np.all(diff[1]>=0),('Q1 A0 identity',i,j)

 pw=powers((cp,sp),4);kw=powers((ck,sk),56)
 c=source(pw)
 U=[complex_apply(mat[0],c[0])]
 R=[complex_apply(K[0],c[0])]
 for j in [1,2]:
  U.append(ca(complex_apply(mat[j],c[0]),complex_apply(mat[0],c[j])))
  R.append(ca(complex_apply(K[j],c[0]),complex_apply(K[0],c[j])))
 # residual at basepoint = exp(ip_i/2) K0 c
 phasep=cshape((cp,sp),(Np,4,1));R0=cm(R[0],phasep)
 for j in [1,2]:
  R[j]=ca(cm(R[j],phasep),cm(R0,ci(I(np.eye(4)[j][None,:,None]/2))))
 R[0]=R0
 return k,zker,kw,U,R,f[0],qhj[0],bp[0]
# actual smoothing integer moments
w={0:1}
for _ in range(J):
 z=defaultdict(int)
 for x,t in w.items():
  for y in [-1,0,1]:z[x+y]+=t
 w=z
ys=list(w);ws=[w[x] for x in ys];denw=3**J
polys=[(0,1),(3,2),(0,),(3,),(1,),(2,)]
alpha=[tuple(sum(x==j for x in q) for j in range(4)) for q in polys]
def qm(pidx,k,zker,kw,Us):
 U=Us[0]
 Np=len(pidx);nc=U[0][0].shape[-1]
 E=[]
 for r in range(4):
  z=cr(I(np.zeros((Np,81,4))))
  for y in ys:z=ca(z,cs(kw[2*y],I(w[y]*y**r)))
  E.append(cs(z,D(I(1),I(denw))))
 PP=I(np.ones((Np,81,4)))
 for y in range(1,28):PP=A(PP,M(I(2),kw[2*y][0]))
 PP=D(PP,I(55))
 PPd=I(np.zeros((Np,81,4)))
 for y in range(1,28):PPd=A(PPd,M(I(-2*y),kw[2*y][1]))
 PPd=D(PPd,I(55*L))
 constants=[D(I(sum(w[y]*y**r for y in ys)),I(denw)) for r in range(4)]
 cache={}
 def moment(r,mask):
  key=(tuple(r),tuple(sorted(mask)))
  if key in cache:return cache[key]
  t=cr(I(1))
  for j,v in enumerate(r):t=cm(t,cr(constants[v]) if j in mask else cf(E[v],(...,j)))
  cache[key]=t
  return t
 W0=[moment(r,[]) for r in alpha]
 def dmom(r,mask,j):
  return cr(I(0)) if j in mask else cm(ci(D(I(1),I(L))),moment(tuple(x+(i==j) for i,x in enumerate(r)),mask))
 Hder=[cr(I(np.zeros((Np,81,nc)))) for _ in [1,2]]
 H=[cr(I(np.zeros((Np,81,nc)))) for r in alpha]
 kt=M(I(2),kw[1][1]);safe=where(zker,I(1),kt)
 for t in range(4):
  for bits in itertools.product([0,1],repeat=3):
   S0=[j for j,bit in zip([j for j in range(4) if j!=t],bits) if bit]
   wt=D(I(math.factorial(len(S0))*math.factorial(3-len(S0))),I(24));prodP=I(1)
   for j in S0:prodP=M(prodP,get(PP,(...,j)))
   for h,r in enumerate(alpha):
    numerator=csub(cs(moment(r,S0+[t]),get(PP,(...,t))),moment(r,S0))
    val=cm(numerator,ci(D(I(1),get(safe,(...,t)))))
    rr=tuple(x+(j==t) for j,x in enumerate(r))
    val=cwhere(zker[:,:,t],moment(rr,S0),val)
    H[h]=ca(H[h],cm(cshape(cs(val,M(wt,prodP)),(Np,81,1)),cf(U,(slice(None),slice(None),t,slice(None)))))
    if h in [2,3]:
     j=h-1
     prodPd=I(0)
     if j in S0:
      prodPd=get(PPd,(...,j))
      for q in S0:
       if q!=j:prodPd=M(prodPd,get(PP,(...,q)))
     nd=csub(ca(cs(dmom(r,S0+[t],j),get(PP,(...,t))),cs(moment(r,S0+[t]),get(PPd,(...,t)) if t==j else I(0))),dmom(r,S0,j))
     ktder=D(get(kw[1][0],(...,t)),I(L)) if t==j else I(0)
     vdn=cm(ci(D(I(1),get(safe,(...,t)))),csub(nd,cs(numerator,D(ktder,get(safe,(...,t))))))
     if t==j:
      r2=tuple(x+2*(i==t) for i,x in enumerate(r))
      vdz=cm(ci(D(I(1),I(2*L))),csub(moment(r2,S0+[t]),cs(moment(r,S0+[t]),I(252))))
     else:vdz=dmom(rr,S0,j)
     vd=cwhere(zker[:,:,t],vdz,vdn)
     Hd=ca(cs(vd,M(wt,prodP)),cs(val,M(wt,prodPd)))
     HV=cs(val,M(wt,prodP))
     uv=cf(U,(slice(None),slice(None),t,slice(None)))
     ud=cf(Us[j],(slice(None),slice(None),t,slice(None)))
     Hder[j-1]=ca(Hder[j-1],ca(cm(cshape(Hd,(Np,81,1)),uv),cm(cshape(HV,(Np,81,1)),ud)))

 Q=[];Qder=[];Qalias=[]
 p=M(PI,D(I(2*pidx),I(n)));eip=(trig(p,True),trig(p,False))
 for i in range(4):
  ep=cshape(cf(eip,(slice(None),i)),(Np,1,1));om=csub(cr(I(1)),ep);op=ca(cr(I(1)),ep)
  ls=cr(I(0));ts=cr(I(0))
  for r in range(L):
   z=cf(kw[2*r+1],(...,i));ls=ca(ls,z);ts=ca(ts,cs(z,I(2*r-L+1)))
  u=cf(U,(slice(None),slice(None),i,slice(None)))
  line=cm(cshape(ls,(Np,81,1)),u);tline=cm(cshape(ts,(Np,81,1)),u)
  aa=D(I(-1),I(L**2));dd=aa
  hx=[D(aa,I(2)),D(dd,I(2)),I(0),I(0),I(0),I(0)]
  dh=[I(0),I(0),M(aa,I(L)) if i==1 else I(0),M(dd,I(L)) if i==2 else I(0),I(0),I(0)]
  slope=[I(0),I(0),I(0),I(0),aa if i==0 else I(0),dd if i==3 else I(0)]
  val=cr(I(np.zeros((Np,81,nc))))
  for j in range(6):
   val=ca(val,cs(cm(cshape(W0[j],(Np,81,1)),line),A(M(I(2),hx[j]),dh[j])))
   val=ca(val,cm(ca(csub(cs(om,hx[j]),cs(op,M(I(L),slope[j]))),cr(dh[j])),H[j]))
   val=ca(val,cs(cm(cshape(W0[j],(Np,81,1)),tline),slope[j]))
  Q0=csum(val,1);qout=[Q0];qdout=[];qal=[val]
  for j in [1,2]:
   ii=0 if j==1 else 3;c=M(aa,I(L));jj=2 if j==1 else 3
   val=cs(ca(cs(cm(cshape(W0[jj],(Np,81,1)),line),I(2)),cm(om,H[jj])),c)
   if i==ii:val=ca(val,cs(cm(cshape(moment((0,0,0,0),[]),(Np,81,1)),tline),c))
   qout.append(csum(val,1));qal.append(val)
   lsd=cr(I(0));tsd=cr(I(0))
   if i==j:
    for r in range(L):
     z=cm(ci(D(I(2*r+1),I(2*L))),cf(kw[2*r+1],(...,i)))
     lsd=ca(lsd,z);tsd=ca(tsd,cs(z,I(2*r-L+1)))
   ud=cf(Us[j],(slice(None),slice(None),i,slice(None)))
   lined=ca(cm(cshape(ls,(Np,81,1)),ud),cm(cshape(lsd,(Np,81,1)),u) if i==j else cr(I(0)))
   tlined=ca(cm(cshape(ts,(Np,81,1)),ud),cm(cshape(tsd,(Np,81,1)),u) if i==j else cr(I(0)))
   Wd=dmom(alpha[jj],[],j)
   deriv=ca(cs(ca(cm(cshape(Wd,(Np,81,1)),line),cm(cshape(W0[jj],(Np,81,1)),lined)),I(2)),cm(om,Hder[j-1]))
   if i==j:deriv=csub(deriv,cm(cm(ci(I(1)),ep),H[jj]))
   if i==ii:deriv=ca(deriv,ca(cm(cshape(dmom((0,0,0,0),[],j),(Np,81,1)),tline),cm(cshape(moment((0,0,0,0),[]),(Np,81,1)),tlined)))
   qdout.append(csum(cs(deriv,c),1))
  Q.append(cstack(qout,1));Qder.append(cstack(qdout,1));Qalias.append(cstack(qal,2))
 return cstack(Q,1),cstack(Qder,1),cstack(Qalias,2)
# exact integer oriented fine Wilson coefficients, common 1/L²
wp=[]
for i,j in itertools.combinations(range(4),2):
 ei=np.eye(4,dtype=int)[i];ej=np.eye(4,dtype=int)[j]
 inds=[i,j,i,j];sg=[1,1,-1,-1];low=[np.zeros(4,dtype=int),ei,ej,np.zeros(4,dtype=int)]
 delta=[2*low[r]+np.eye(4,dtype=int)[inds[r]] for r in range(4)]
 pp=np.zeros((4,3),dtype=int)
 for r in range(4):
  if inds[r]==0:pp[r]=-sg[r]*np.array([low[r][1],1,0])
  if inds[r]==3:pp[r]=-sg[r]*np.array([low[r][2],0,1])
 P=pp.sum(axis=0);cc=np.array([pp[:r].sum(axis=0)-pp[r+1:].sum(axis=0) for r in range(4)])
 for r,s in itertools.product(range(4),repeat=2):
  if r==s:continue
  M0=(P*np.sign(s-r)+cc[r]-cc[s])*sg[r]*sg[s]
  if np.any(M0):wp.append((inds[r],inds[s],delta[r],delta[s],M0))

def ccat(a,b,axis=-1):return tuple(tuple(np.concatenate([x,y],axis=axis) for x,y in zip(u,v)) for u,v in zip(a,b))
def interval_zero(a):
 return np.all(a[0]<=0)&np.all(a[1]>=0)
def ldl_solve(M0,B):
 # M0 is N x 4 x 4 real SPD interval, B N x 4 x 2 complex
 Dg=[];Lg={}
 for i in range(4):
   z=get(M0,(slice(None),i,i))
   for j in range(i):z=S(z,M(Dg[j],sq(Lg[i,j])))
   assert np.all(z[0]>0),('positive pivot',i,np.min(z[0]))
   Dg.append(z)
   for k in range(i+1,4):
    v=get(M0,(slice(None),k,i))
    for j in range(i):v=S(v,M(Dg[j],M(Lg[k,j],Lg[i,j])))
    Lg[k,i]=D(v,z)
 Y=[]
 for i in range(4):
  z=cf(B,(slice(None),i,slice(None)))
  for j in range(i):z=csub(z,cs(Y[j],tuple(t[:,None] for t in Lg[i,j])))
  Y.append(z)
 Z=[cs(Y[i],tuple(t[:,None] for t in D(I(1),Dg[i]))) for i in range(4)]
 X=[None]*4
 for i in reversed(range(4)):
  z=Z[i]
  for j in range(i+1,4):z=csub(z,cs(X[j],tuple(t[:,None] for t in Lg[j,i])))
  X[i]=z
 return cstack(X,1)
grid=np.array(list(itertools.product(np.arange(-n//2,n//2),repeat=4)))
batch=int(sys.argv[2]) if len(sys.argv)>2 else 32
vals=[];max_width=0.
for st in range(0,len(grid),batch):
 pi=grid[st:st+batch];Np=len(pi)
 k,zker,kw,U,R,f,qh,bl=response(pi)
 basis=(I(np.broadcast_to(np.eye(4)[None,None,:,:],(Np,81,4,4))),I(np.zeros((Np,81,4,4))))
 Us=[ccat(U[0],basis)]+[ccat(U[j],(I(np.zeros((Np,81,4,4))),I(np.zeros((Np,81,4,4))))) for j in [1,2]]
 Q,Qd,Qal=qm(pi,k,zker,kw,Us)
 Qfull=cf(Q,(slice(None),slice(None),0,slice(0,2)))
 for j in [1,2]:Qfull=ca(Qfull,cm(ci(I(1)),cf(Qd,(slice(None),slice(None),j-1,slice(0,2)))))
 F=[cr(I(np.zeros((Np,81,2)))) for i in range(4)]
 for i,j,x,y,M0 in wp:
   phs=phase(kw,x-y);phs=tuple(tuple(np.broadcast_to(a,(Np,81))[...,None] for a in b) for b in phs)
   u=cf(U[0],(slice(None),slice(None),i,slice(None)))
   z=cs(u,I(M0[0]))
   for l in [1,2]:z=ca(z,cs(csub(cm(ci(I(L)),cf(U[l],(slice(None),slice(None),i,slice(None)))),cs(u,I(x[l]/2))),I(M0[l])))
   F[j]=ca(F[j],cs(cm(phs,z),I(L**2)))
 F=cstack(F,2)
 p=M(PI,D(I(2*pi),I(n)));cp=trig(D(p,I(2)),True);sp=trig(D(p,I(2)),False)
 cp=where(np.abs(pi)==n//2,I(0),cp);sp=where(pi==0,I(0),sp)
 ep=cshape((cp,sp),(Np,1,4,1))
 F=ca(F,cs(cm(cj(ep),cshape(Qfull,(Np,1,4,2))),tuple(z[...,None] for z in f)))
 ep2=cm((cp,sp),(cp,sp));dm=csub(ep2,cr(I(1)))
 FC=cn(csum(cm(cshape(cj(dm),(Np,4,1)),Qfull),1))
 for l in range(3):
  r=R[l] if l==0 else cm(ci(I(1)),R[l])
  B=cf(Qal,(slice(None),slice(None),slice(None),l,slice(2,6)))
  z=cm(cshape(r,(Np,1,4,1,2)),cshape(cj(B),(Np,81,4,4,1)))
  F=ca(F,csum(z,2))
 for i,j in [(0,1),(3,2)]:
  FC=ca(FC,cm(cshape(ca(cr(I(1)),cj(cf(ep2,(slice(None),i)))),(Np,1)),cm(ci(I(1)),cf(R[j],(slice(None),i,slice(None))))))
 # exact gauge horizontality before quotient
 G=csub(cm(ci(I(1)),csum(cs(F,tuple(v[...,None] for v in qh)),2)),cs(cshape(FC,(Np,1,2)),tuple(v[...,None] for v in bl)))
 assert interval_zero(G[0]) and interval_zero(G[1]),('gauge force',st,np.max(G[0][0]),np.min(G[0][1]),np.max(G[1][0]),np.min(G[1][1]))
 max_width=max(max_width,float(np.max(G[0][1]-G[0][0])),float(np.max(G[1][1]-G[1][0])))
 # quotient inverse
 den=isum(sq(qh),axis=2);pz=np.all(pi==0,axis=1);zero=pz[:,None]&np.all(aliases[None,:,:]==0,axis=2);safe=where(zero,I(1),den)
 P=stack([stack([S(I(1 if i==j else 0),D(M(get(qh,(...,i)),get(qh,(...,j))),safe)) for j in range(4)],2) for i in range(4)],2)
 a0=cs(csum(cs(cshape(F,(Np,81,1,4,2)),tuple(v[...,None] for v in P)),3),tuple(v[:,:,None,None] for v in D(I(1),M(safe,I(L**4)))))
 S0=stack([stack([D(isum(D(M(M(get(f,(...,i)),get(f,(...,j))),get(P,(slice(None),slice(None),i,j))),safe),axis=1),I(L**4)) for j in range(4)],1) for i in range(4)],1)
 M0=A(S0,I(np.eye(4)))
 ph=M(I(2),sp);qg=csum(cs(a0,tuple(v[...,None] for v in f)),1)
 Mg=ldl_solve(M0,qg)
 Mph=ldl_solve(M0,cshape((ph,I(np.zeros((Np,4)))),(Np,4,1)))
 rho=isum(M(ph, get(Mph[0],(slice(None),slice(None),0))),axis=1)
 rho=where(pz,I(1),rho)
 qMg=cm(ci(I(-1)),csum(cs(Mg,tuple(v[...,None] for v in ph)),1))
 X=cs(ca(qMg,FC),tuple(v[:,None] for v in D(I(1),rho)))
 X=cwhere(pz[:,None],cr(I(0)),X)
 Mq=cshape(cm(ci(I(1)),Mph),(Np,4,1));resw=csub(Mg,cm(Mq,cshape(X,(Np,1,2))))
 v=cs(cshape(resw,(Np,1,4,2)),tuple(a[...,None] for a in f))
 aa=csub(a0,cs(csum(cs(cshape(v,(Np,81,1,4,2)),tuple(a[...,None] for a in P)),3),tuple(a[:,:,None,None] for a in D(I(1),M(safe,I(L**4))))))
 aa=cwhere(pz[:,None,None,None],a0,aa)
 aa=cwhere(zero[:,:,None,None],cs(F,D(I(1),I(L**2))),aa) # use exact rational instead below
 E0=csum(cm(cj(F),aa),axis=(1,2));E1=cm(cj(FC),X);Et=ca(E0,E1)[0]
 vals.append(isum(Et,axis=0))
 if st==0:print('first forcing gauge interval width',max_width,'first energy',vals[-1],flush=True)
E=D(isum(stack(vals,0),axis=0),I(n**4))
print('gauge check all aliases, max interval width',max_width)
np.set_printoptions(precision=17);print('directed anchored exchange source energies',E)
print('directed exchange contribution',D(N(S(get(E,0),get(E,1))),I(64)))
