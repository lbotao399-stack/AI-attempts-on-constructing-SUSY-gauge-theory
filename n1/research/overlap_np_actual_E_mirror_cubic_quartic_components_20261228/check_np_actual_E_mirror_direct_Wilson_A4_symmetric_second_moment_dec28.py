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
def jc(v):return (v,)+(I(0),)*5
def ja(a,b):return tuple(A(x,y) for x,y in zip(a,b))
def jn(a):return tuple(N(x) for x in a)
def js(a,b):return ja(a,jn(b))
def jm(a,b):
 v=[M(a[0],b[0]),A(M(a[1],b[0]),M(a[0],b[1])),A(M(a[2],b[0]),M(a[0],b[2]))]
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  v.append(A(A(M(a[l],b[0]),M(a[0],b[l])),A(M(a[j],b[k]),M(a[k],b[j]))))
 return tuple(v)
def jd(a,b):
 v=[D(a[0],b[0])]
 for j in [1,2]:v.append(D(S(a[j],M(v[0],b[j])),b[0]))
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  v.append(D(S(S(a[l],M(v[0],b[l])),A(M(v[j],b[k]),M(v[k],b[j]))),b[0]))
 return tuple(v)
def jpow(a,k):
 z=jc(I(1))
 for _ in range(k):z=jm(z,a)
 return z
def jget(a,i):return tuple(get(z,i) for z in a)
def jstack(a,axis):return tuple(stack([z[j] for z in a],axis) for j in range(6))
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
 Np=powers[0][0][0].shape[0];c=[[cr(I(np.zeros((Np,2)))) for i in range(4)] for r in range(6)]
 for (i,r),v in row.items():
  z=phase(powers,[-x for x in r])
  z=cs(cshape(z,(Np,1)),I(v))
  c[0][i]=ca(c[0][i],z)
  for j in [1,2]:c[j][i]=ca(c[j][i],cm(z,ci(I(-r[j]/2))))
  for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:c[l][i]=ca(c[l][i],cs(z,I(-r[j]*r[k]/4)))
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
 phj=(ph,M(cp,I(np.eye(4)[1])),M(cp,I(np.eye(4)[2])),M(M(sp,I(-.5)),I(np.eye(4)[1])),I(np.zeros_like(sp[0])),M(M(sp,I(-.5)),I(np.eye(4)[2])))
 qhj=(qh,M(D(ck,I(L)),I(np.eye(4)[1])),M(D(ck,I(L)),I(np.eye(4)[2])),M(D(sk,I(-2*L**2)),I(np.eye(4)[1])),I(np.zeros_like(sk[0])),M(D(sk,I(-2*L**2)),I(np.eye(4)[2])))
 phj=tuple((v[0][:,None,:],v[1][:,None,:]) for v in phj)
 ratio=jd(phj,jwhere(zker,jc(I(1)),qhj));ratio=jwhere(zker,(I(L),I(0),I(0),M(D(I(1-L**2),I(12*L)),I(np.eye(4)[1])),I(0),M(D(I(1-L**2),I(12*L)),I(np.eye(4)[2]))),ratio)
 cosk=trig(k,True);sink=trig(k,False)
 box=(D(A(I(1),M(I(2),cosk)),I(3)),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[1])),M(D(M(I(-2),sink),I(3*L)),I(np.eye(4)[2])),M(D(M(I(-2),cosk),I(3*L**2)),I(np.eye(4)[1])),I(np.zeros_like(cosk[0])),M(D(M(I(-2),cosk),I(3*L**2)),I(np.eye(4)[2])))
 # exact zeros of centered L-box; derivative remains nonzero but J>=4.
 box=(where((pi[:,None,:]==0)&(aliases[None,:,:]!=0),I(0),box[0]),*box[1:])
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
 mat=list(mat);mat[0]=where(pz[:,None,None,None],I(target),mat[0])
 for j in [1,2]:mat[j]=where(pz[:,None,None,None],I(0),mat[j])
 # Harmonic exact second derivatives by Q1 A0=I-K0; principal filter reciprocal
 # f_i^-1=L^-1[1+c J |p|²+c p_i²], with c=(L²-1)/(24 L²).
 c0=D(I(L**2-1),I(24*L**2))
 K2=[]
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  z=np.zeros((Np,4,4));m=I(np.zeros((Np,81,4,4)))
  for i in range(4):
   for r in range(4):
    val=2*int(i==r)*int(j==k)-int(i==j)*int(r==k)-int(i==k)*int(r==j)
    z[:,i,r]=val
    af=D(S(M(c0,I(int(i==r)*(2*J*int(j==k)+2*int(i==j)*int(i==k)))),I(val)),I(L))
    m[0][:,40,i,r]=af[0];m[1][:,40,i,r]=af[1]
  K2.append(I(z));mat[l]=where(pz[:,None,None,None],m,mat[l])
 mat=tuple(mat)
 K=tuple(where(pz[:,None,None],I(0) if j<3 else K2[j-3],z) for j,z in enumerate(K))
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
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  U.append(ca(ca(complex_apply(mat[l],c[0]),complex_apply(mat[0],c[l])),ca(complex_apply(mat[j],c[k]),complex_apply(mat[k],c[j]))))
 return k,zker,kw,U,R

# exact integer polynomial coefficients for second-background Wilson Hessian
exps=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def prod(a,b):
 q=np.zeros(6,dtype=int)
 for i,e in enumerate(exps[:3]):
  for j,f in enumerate(exps[:3]):q[exps.index((e[0]+f[0],e[1]+f[1]))]+=a[i]*b[j]
 return q
wp=[]
for i,j in itertools.combinations(range(4),2):
 ei=np.eye(4,dtype=int)[i];ej=np.eye(4,dtype=int)[j]
 inds=[i,j,i,j];sg=[1,1,-1,-1];low=[np.zeros(4,dtype=int),ei,ej,np.zeros(4,dtype=int)]
 delta=[2*low[r]+np.eye(4,dtype=int)[inds[r]] for r in range(4)]
 pp=np.zeros((4,3),dtype=int)
 for r in range(4):
  if inds[r]==0:pp[r]=-sg[r]*np.array([low[r][1],1,0])
  if inds[r]==3:pp[r]=-sg[r]*np.array([low[r][2],0,1])
 P=pp.sum(axis=0)
 for r,s in itertools.product(range(4),repeat=2):
  M0=-3*prod(P,P)
  if r==s:
   B=P-pp[r]
   M0-=2*prod(pp[r],pp[r])+6*prod(B,B)+4*prod(pp[r],B)
  else:
   i0,j0=sorted([r,s]);R=P-pp[r]-pp[s]-2*pp[i0+1:j0].sum(axis=0)
   M0-=2*(prod(pp[r],pp[r])+prod(pp[s],pp[s]))+6*prod(R,R)
  M0*=sg[r]*sg[s]
  if np.any(M0):wp.append((inds[r],inds[s],delta[r],delta[s],M0))
def mom(U,i,x):
 u=[cf(z,(slice(None),slice(None),i,slice(None))) for z in U]
 v=[u[0]]
 for j in [1,2]:v.append(csub(cm(ci(I(L)),u[j]),cs(u[0],I(x[j]/2))))
 for j,k,l in [(1,1,3),(1,2,4),(2,2,5)]:
  z=csub(cs(u[0],I(x[j]*x[k]/4)),cm(ci(I(L)),ca(cs(u[j],I(x[k]/2)),cs(u[k],I(x[j]/2)))))
  v.append(ca(z,cs(u[l],I(-L**2))))
 return v
grid=np.array(list(itertools.product(np.arange(-n//2,n//2),repeat=4)))
batch=int(sys.argv[2]) if len(sys.argv)>2 else 64
out=[]
for st in range(0,len(grid),batch):
 pi=grid[st:st+batch]
 k,zker,kw,U,R=response(pi)
 vals=I(0)
 for i,j,x,y,M0 in wp:
  phs=phase(kw,x-y);phase0=tuple(tuple(np.broadcast_to(a,(len(pi),81))[...,None] for a in b) for b in phs)
  u=mom(U,i,x);v=mom(U,j,y)
  z=cs(cm(u[0],cj(v[0])),I(M0[0]))
  for l in [1,2]:
   z=ca(z,cs(ca(cm(u[l],cj(v[0])),cm(u[0],cj(v[l]))),I(M0[l]/2)))
  for r,s,l in [(1,1,3),(1,2,4),(2,2,5)]:
   zz=ca(ca(cm(u[l],cj(v[0])),cm(u[0],cj(v[l]))),ca(cm(u[r],cj(v[s])),cm(u[s],cj(v[r]))))
   z=ca(z,cs(zz,I(M0[l]/4)))
  zz=cm(phase0,z)[0]
  vals=A(vals,isum(S(get(zz,(slice(None),slice(None),0)),get(zz,(slice(None),slice(None),1)))))
 out.append(vals)
 if st==0:print('first second-jet batch',vals,flush=True)
res=D(isum(stack(out,0)),I(6*128*n**4))
print('DIRECTED mixed direct Wilson A4 part',res)
