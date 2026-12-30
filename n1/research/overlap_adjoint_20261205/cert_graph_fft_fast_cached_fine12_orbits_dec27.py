"""General p≠0 exact interval projected response, actual full alias covariance.
Low rank 4x4 gauge + 2x2 spin Schur complement, no dense eigenvalues or truncation."""
import numpy as np,itertools as it,functools as ft,time,os,math
from pathlib import Path
ns2={}
src=Path('cert_graph_principal_fine9_dec27.py').read_text().split('# Exact coarse transverse covariance')[0]
prefix=src.split('def frac')[0]+"""
Dtrig=np.load('cert_trig_fine12_dec27.npz')
@ft.cache
def trig(n):
 return tuple(iv.mpf([float(x[0]),float(x[1])])for x in [Dtrig['S'][n%48],Dtrig['C'][n%48]])
def sin(n):return trig(n%48)[0]
def cos(n):return trig(n%48)[1]
def ex(n):return cos(n)+j*sin(n)
def box(a):return (float(np.nextafter(float(a.a),-np.inf)),float(np.nextafter(float(a.b),np.inf)))
"""+src[src.index('m=runpy'):];exec(prefix,ns2)

iv=ns2['iv'];z=ns2['z'];j=ns2['j'];one=ns2['one'];sin=ns2['sin'];cos=ns2['cos'];ex=ns2['ex'];box=ns2['box'];Ga=ns2['Ga'];gam=ns2['gam'];I=ns2['I'];zeros=ns2['zeros'];block=ns2['block'];diag=ns2['diag'];sliceM=ns2['sliceM'];trace=ns2['trace'];adj=ns2['adj'];inv=ns2['inv']
sq3=iv.sqrt(3);Pplus=(I+Ga)/2;Pminus=(I-Ga)/2;perms=list(it.permutations(range(4)));idxs=list(it.product(range(-1,2),repeat=4));ind={l:a for a,l in enumerate(idxs)};orig=ind[(0,0,0,0)]
bits=tuple(map(int,os.environ.get('PKEY','1011')));assert len(bits)==4 and any(bits) and max(bits)<=2
ks=[tuple(4*bits[i]+16*l[i]for i in range(4))for l in idxs];p=[12*x for x in bits];active={a for a,l in enumerate(idxs)if all(bits[i]or l[i]==0 for i in range(4))}
zero4=zeros(4,1)
def conj(x):return iv.mpc(x.real,-x.imag)
def iz(n):return iv.mpf(n)
def prod(xs):
 y=iv.mpf(1)
 for x in xs:y*=x
 return y
@ft.cache
def W(q,m=5):
 q=q%48
 if q==0:return iv.mpf(1)
 if q in (16,32):return iv.mpf(0)
 return ((1+2*cos(q))/3)**m
@ft.cache
def Wpatch(q):
 if q%48==0:return iv.mpf(1)
 # centered patch size (2J+6)L+1=55 
 return (1+2*sum(cos(i*q)for i in range(1,28)))/55
@ft.cache
def line(q,k):
 q=q%48;k=k%48
 if k==0:
  if q in (0,16,32):return z
  deriv=-iv.mpf(10)/3 * sin(q)*((1+2*cos(q))/3)**4
  return -j*deriv
 return (W(q+k)-W(q))/(ex(k)-1)
sets=[[(tuple(i for i in range(4)if i!=mu and m&(1<<i)),tuple(i for i in range(4)if i!=mu and not m&(1<<i)))for m in range(16)if not m&(1<<mu)]for mu in range(4)]
@ft.cache
def pathcoeff(q,k):
 out=[z for _ in range(4)]
 for mu in range(4):
  v=z
  for before,after in sets[mu]:
   c=math.factorial(len(before))*math.factorial(len(after))
   v+=c*prod(W(q[d]+k[d])for d in before)*prod(W(q[d])for d in after)/24
  out[mu]=j*v*line(q[mu],k[mu])/sq3
 return tuple(out)
def S1(q,amps):
 return sum(sum(a*b for a,b in zip(pathcoeff(q,k),v)) for k,v in amps.items())
@ft.cache
def fineP(q):
 h=3-sum(cos(n)for n in q);s=[sin(n)for n in q];e=iv.sqrt(h**2+sum(a*a for a in s))
 H=Ga*(h*I+sum((j*a*g for a,g in zip(s,gam)),zeros(4,4)));return (I-H/e)/2,(I+H/e)/2,e,h,s
# Exact outward-vectorized path coefficient table and interval matrix-vector product.
# Uses same R/Z rectangular operations as direct q interval checker; no opaque BLAS.
vns={}
vpref=Path('cert_q_principal_fine9_dec27.py').read_text().split('tabS=[];tabC=[]')[0]
exec(vpref,vns);VR=vns['R'];VZ=vns['Z'];vup=vns['up'];vdown=vns['down']
TD=np.load('cert_trig_fine12_dec27.npz')
def vsin(q):
 x=TD['S'][q%48];return VR(x[...,0],x[...,1])
def vcos(q):
 x=TD['C'][q%48];return VR(x[...,0],x[...,1])

def maskR(mask,a,b):
 return VR(np.where(mask,a.lo,b.lo),np.where(mask,a.hi,b.hi))
def VW(q):
 base=(1+2*vcos(q))/3;w=base*base*base*base*base
 return maskR(q%48==0,VR(1),maskR((q%48==16)|(q%48==32),VR(0),w))
def Vline(q,k):
 kk=k%48==0;ck=vcos(k)-1;sk=vsin(k);num=VW(q+k)-VW(q)
 den=maskR(kk,VR(1),ck.sq()+sk.sq())
 real=num*ck/den;imag=-num*sk/den
 base=(1+2*vcos(q))/3;deriv=VR(10)/3*vsin(q)*base*base*base*base
 deriv=maskR((q%48==0)|(q%48==16)|(q%48==32),VR(0),deriv)
 return VZ(maskR(kk,VR(0),real),maskR(kk,deriv,imag))
def Vtable(qs,waves):
 q=np.array(qs)[:,None,:];k=np.array(waves)[None,:,:];w0=VW(q);w1=VW(q+k);rr=[];ii=[]
 for mu in range(4):
  a=VR(0)
  for before,after in sets[mu]:
   v=VR(math.factorial(len(before))*math.factorial(len(after)))/24
   for d in before:v=v*w1[...,d]
   for d in after:v=v*w0[...,d]
   a=a+v
  z0=Vline(q[...,mu],k[...,mu]);z1=z0*a/VR(3).sqrt()*1j
  rr.append(z1.r);ii.append(z1.i)
 return VZ(VR(np.stack([x.lo for x in rr],axis=-1),np.stack([x.hi for x in rr],axis=-1)),VR(np.stack([x.lo for x in ii],axis=-1),np.stack([x.hi for x in ii],axis=-1)))
Vtab={}
for b in [1,-1]:
 waves=[tuple(b*n for n in k)for k in ks];qs=[tuple(4*b*bits[i]+16*l[i]for i in range(4))for l in idxs]
 Vtab[b]=(Vtable([(0,0,0,0)],waves),Vtable(qs,[tuple(-n for n in k)for k in waves]))
def vmb(zs):
 rlo,rhi,ilo,ihi=[],[],[],[]
 for a in zs:
  rl,rh=box(a.real);il,ih=box(a.imag);rlo.append(rl);rhi.append(rh);ilo.append(il);ihi.append(ih)
 return VZ(VR(np.array(rlo),np.array(rhi)),VR(np.array(ilo),np.array(ihi)))
def Vmat(T,ii,amps,ss=None):
 tab=T[:,ii,:] if ss is None else T[np.array(ss)[:,None],np.array(ii)[None,:],:]
 v=vmb(amps);v=VZ(VR(v.r.lo.reshape(len(ii),4),v.r.hi.reshape(len(ii),4)),VR(v.i.lo.reshape(len(ii),4),v.i.hi.reshape(len(ii),4)))
 z0=tab*v
 r=z0.r.sum(axis=2).sum(axis=1);im=z0.i.sum(axis=2).sum(axis=1)
 return [iv.mpc(iv.mpf([float(a),float(b)]),iv.mpf([float(c),float(d)]))for a,b,c,d in zip(r.lo,r.hi,im.lo,im.hi)]
def VS1(b,w,support):
 ii=list(w);amps=[w[n][i,0] if b==1 else conj(w[n][i,0])for n in ii for i in range(4)]
 lam=Vmat(Vtab[b][0],ii,amps)[0];ss=sorted(support)
 eta=Vmat(Vtab[b][1],ii,[conj(x)for x in amps],ss)
 return lam,dict(zip(ss,eta))
# exact covariance, including longitudinal correction 
gp=iv.matrix([(ex(x)-1)if x else z for x in p]);dp=(adj(gp)*gp)[0,0].real;Pr=I-gp*adj(gp)/dp
Gt=[];Qr=[];Am=[];Delta=[];U=[]
for a,k in enumerate(ks):
 g=iv.matrix([(ex(x)-1)if x%48 else z for x in k]);delta=sum(2-2*cos(x)for x in k);Delta.append(delta)
 gt=(I-g*adj(g)/delta)/delta;Gt.append(gt)
 ww=[W(x,6)for x in k];uw=[Wpatch(x)for x in k];psi=[]
 for mu in range(4):
  if k[mu]%48==0:psi.append(z);continue
  av=(uw[mu]-1)/g[mu];bv=(uw[mu]-ww[mu])/g[mu];v=z
  for before,after in sets[mu]:
   c=math.factorial(len(before))*math.factorial(len(after))
   v+=c*prod(uw[d]for d in before)*(bv*prod(ww[d]for d in after)-av)/24
  psi.append(v)
 cd=[prod(ww)*(1+ex(k[i])+ex(2*k[i]))/9 for i in range(4)]
 diagonal=zeros(4,4)
 for i in range(4):diagonal[i,i]=cd[i]
 Qr.append(diagonal+gp*iv.matrix([psi])/9)
 A=Pr*diagonal if a in active else zeros(4,4);Am.append(A);U.append(gt*adj(A))
r=9*iv.matrix([(ex(x)-1)if x%48 else z for x in ks[orig]])
Ki=inv(I+sum((Am[a]*U[a]for a in active),zeros(4,4)))
def image(t,x):
 # x is exact transverse range Q'^T; T†x=x and rr†x=0, also at principal
 u=x/Delta[t]
 if t in active:
  v=Ki*Am[t]*u;w={a:-U[a]*v for a in active};w[t]+=u
 else:w={t:u}
 shift=r*(adj(gp)*sum((Qr[a]*v for a,v in w.items()),zero4))[0,0]/dp
 if orig in w:w[orig]-=shift
 else:w[orig]=-shift
 return w
# Spin projected Schur core of all required aliases, exact rank2 Woodbury.
cores={}
for b in [1,-1]:
 qs=[tuple(4*b*bits[i]+16*l[i]for i in range(4))for l in idxs]
 P=[];f=[];rr=[iv.mpf(0)for _ in range(4)]
 for a,q in enumerate(qs):
  Pm,Pp,e,h,s=fineP(q);P.append(Pp)
  fl=prod(W(x)for x in q)/sq3 if a in active else iv.mpf(0);f.append(fl)
  if a in active:
   for mu in range(4):rr[mu]+=fl**2*s[mu]/(e+h)
 norm=sum(v*v for v in rr);H=(I+Ga*((1-norm)*I+sum((2*j*v*g for v,g in zip(rr,gam)),zeros(4,4)))/(1+norm))/2
 C=I-H;d=[Pp[0,0].real for Pp in P];assert all(x.a>0 for x in d)
 ac=C[0,0].real;alpha=ac/(1+ac*sum(f[a]**2/d[a]for a in active))
 K={a:f[a]*(sliceM(P[a],[0,1],[2,3])+sliceM(C,[0,1],[2,3]))for a in active}
 def apply(A):
  sample=next(iter(A.values()));y=sum((f[a]*A[a]/d[a]for a in active if a in A),zeros(sample.rows,sample.cols))
  return {a:A.get(a,zeros(sample.rows,sample.cols))/d[a]-alpha*f[a]/d[a]*y for a in set(A)|active}
 Kt=apply(K)
 bb=sliceM(C,[2,3],[2,3])+sum((f[a]**2*sliceM(P[a],[2,3],[2,3])for a in active),zeros(2,2))
 schur=inv(bb-sum((adj(K[a])*Kt[a]for a in active),zeros(2,2)))
 cores[b]=(qs,P,f,C,d,alpha,K,Kt,schur)
def response(w):
 Y=zeros(4,4)
 for b in [1,-1]:
  qs,P,f,C,d,alpha,K,Kt,schur=cores[b]
  amps={tuple(b*n for n in ks[a]):[v[i,0] if b==1 else conj(v[i,0])for i in range(4)]for a,v in w.items()}
  back={tuple(-n for n in k):[conj(x)for x in v]for k,v in amps.items()}
  # H1 blocks only gauge-support aliases, map b*l 
  Pin={};Pout={};P2={}; 
  for a in w:
   l=idxs[a];t=ind[tuple(b*x for x in l)];kb=tuple(b*n for n in ks[a]);amp=amps[kb]
   H1=Ga*sum((j*amp[mu]*ex(-kb[mu]//2)*(cos(kb[mu]//2)*gam[mu]-j*sin(kb[mu]//2)*I)for mu in range(4)),zeros(4,4))
   Pm,Pp,e,h,s=fineP(kb)
   Pin[t]=Pm*H1*Pminus/(1+e);Pout[t]=Pplus*adj(H1)*Pp/(1+e)
   P2[t]=Pplus*adj(H1)*(Pm-Pp)*H1*Pminus/(1+e)
  support=set(Pin)|active;lam,eta=VS1(b,w,support)
  Tc=sq3*conj(lam)*Pplus*C
  Tf={a:sq3*Pout.get(a,zeros(4,4))for a in support}
  X={a:sliceM(Tf[a]+f[a]*Tc,range(4),[0,1])for a in support}
  Xb=sliceM(Tc+sum((f[a]*Tf[a]for a in active),zeros(4,4)),range(4),[2,3])
  V={a:sq3*Pin.get(a,zeros(4,4))+3*conj(eta[a])*P[a]*Pminus for a in support}
  Zt={a:sliceM(V[a],[0,1],range(4))for a in support}
  Zb=sliceM(sum((f[a]*V[a]for a in active),zeros(4,4))+sq3*lam*Pminus,[2,3],range(4))
  y=sum((f[a]*Zt[a]/d[a]for a in active),zeros(2,4))
  Ztilde={a:Zt[a]/d[a]-alpha*f[a]/d[a]*y for a in support}
  contract=sum((X[a]*Ztilde[a]for a in support),zeros(4,4))
  contract+=(Xb-sum((X[a]*Kt[a]for a in active),zeros(4,2)))*schur*(Zb-sum((adj(K[a])*Ztilde[a]for a in active),zeros(2,4)))
  Y+=3*sum(P2.values(),zeros(4,4))+6*sq3*sum((conj(eta[a])*Pout[a]*Pminus for a in Pout),zeros(4,4))-2*contract
 return -trace(adj(sliceM(gam[1],[0,1],[2,3]))*sliceM(Y,[0,1],[2,3]))/6
key=''.join(map(str,bits));data=np.load('cert_q_fft_fine12_p'+key+'_bounds_dec27.npz');Q=data['Q'];ref=-1.4222681531467987e-5/2 if key=='1000' else float('nan')
def interval(a):return iv.mpf([float(a[0]),float(a[1])])
# p1011 uses permutation of equal nonzero transverse axes + profile sign.
# Other bits generalized: group transverse axes by bit; signs only where p=0.
def orbit(l):
 vals=set();groups=[[i for i in [0,2,3]if bits[i]==d]for d in [0,1,2]]
 for choices in it.product(*[list(it.permutations([l[i]for i in g])) for g in groups]):
  r=list(l)
  for g,q in zip(groups,choices):
   for i,v in zip(g,q):r[i]=v
  free=[i for i in range(4)if bits[i] in (0,2)]
  for ss in it.product([-1,1],repeat=len(free)):
   rr=r.copy()
   for i,v in zip(free,ss):
    if v<0:rr[i]=(-rr[i]-(1 if bits[i]==2 else 0)+1)%3-1
   vals.add(tuple(rr))
 return vals
rows=[];zero_count=0;seen=set();ans=iv.mpf(0);start=time.time();todo=os.environ.get('SINGLE')
for t,l in enumerate(idxs):
 if l in seen:continue
 orb=orbit(l);seen|=orb
 if todo and l!=tuple(map(int,todo.split(','))):continue
 if any(ks[t][i]%48==24 for i in [0,2,3])or all(ks[t][i]%48==0 for i in [0,2,3]):
  zero_count+=len(orb);continue
 A=-Q[t,...,::-1]
 if max(abs(A.mean(axis=-1)).ravel())<1e-20:raise RuntimeError(('potential exact zero needs proof',l))
 a,b=np.unravel_index(np.argmax(abs(A.mean(axis=-1))), (4,4));pv=interval(A[a,b]);assert not pv.a<=0<=pv.b
 x=image(t,iv.matrix([ex(ks[t][i]//2)*interval(A[i,a])for i in range(4)]));y=image(t,iv.matrix([ex(ks[t][i]//2)*interval(A[i,b])for i in range(4)]))
 fp=response({n:x[n]+j*y[n]for n in x});fm=response({n:x[n]-j*y[n]for n in x})
 tr=-(fp.real-fm.real)/(2*pv);m=len(orb);ans+=m*tr
 print('alias',l,'weight',m,'support',len(x),'interval',box(tr),'elapsed',time.time()-start,flush=True)
 rows.append([*l,m,*box(tr)])
 if todo:break
if not todo:
 print('CERT FULL',key,'total trace',box(ans),'individual percolor',box(ans/(4*12**4)),'eigen ref',ref,'multiplicities',sum(r[4]for r in rows),'exact zero aliases',zero_count,flush=True)
 assert sum(r[4]for r in rows)+zero_count==81
 np.savez('cert_graph_fft_fast_fine12_p'+key+'_bounds_dec27.npz',rows=rows,total=box(ans),per=box(ans/(4*12**4)))
