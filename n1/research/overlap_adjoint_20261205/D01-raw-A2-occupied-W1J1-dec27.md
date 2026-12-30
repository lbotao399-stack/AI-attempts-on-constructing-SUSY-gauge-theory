# Direct occupied W1×J1 raw A2 covariance
Signed Dot D01 numerical lane Dec27. Same finite first bare root block L3,J6,M1,P,Q,external p,b as D01-root-mixed-raw-source-A1-covariance. Native spin color factor2 per link. Stationary first graph W1(A_tr b,b)=0 exact by stationary match; only internal W1 fluctuation in linear external read. J1 has three one-spin pieces: raw clover F1 external × Eh1 internal (native color combined with graph −8), F1 internal × Eh1 external actual mean/coarse H (+8), raw clover F2 external/internal × Eh0 (+4). Future graph internal pair color trace zero. Cross hole/creator contraction (1−M_D(q)) with q=−p−P, exact direct same-alias free M_D from D01-W1-future-raw-A1-covariance; surviving common hole current frame. Gaussian cross covariance C(P) and all external A_tr aliases. Sym over P/−P important. Finite D3: projections P [−2.01950875015,+11.6719720606,−37.8344728698], −P [−1.45554330923,−8.53777430124,+41.8376311847], sym [−1.73752602969,+1.56709887966,+2.00157915745], sum +1.8311520074240868. Internal M∞: P [−2.05259289613,+11.4440117062,−38.4545108877], −P [−1.53818601950,−7.52705411277,+44.2133946489], sym [−1.79538945782,+1.95847879673,+2.87944188059], sum+3.0425312195047525. Fixed p finite diagnostic, not dressed soft coefficient; internal momentum q nonzero makes covariance limit legitimate but surviving external scaling and p-first marginal remains. No score/γ.
```python
from scipy.linalg import block_diag
import numpy as np,itertools as it,time
G={};S={};exec("import numpy as np,itertools as it\nfrom collections import defaultdict\nfrom math import pi\nL=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2\nw=np.array([1.])\nfor _ in range(J):w=np.convolve(w,np.ones(L)/L)\nw0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w\n# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.\ndef add(*args):\n out=defaultdict(complex)\n for D,c in args:\n  for key,v in D.items():out[key]+=c*v\n return dict(out)\ndef mul(A,B):\n out=defaultdict(complex)\n for a,u in A.items():\n  for b,v in B.items():\n   assert not any(x&y for x,y in zip(a,b))\n   out[tuple(x|y for x,y in zip(a,b))]+=u*v\n return dict(out)\ndef first_path(k,mu,order,which):\n before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;c=1/(2j*np.sin(k[...,mu]/2));a=before|s;b=before\n def key(mask):return (ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask)\n return {key(a):c,key(b):-c}\ndef second_path(k,l,mu,nu,order):\n u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)\n if mu!=nu:return mul(u,v) if order.index(nu)<order.index(mu) else add((mul(u,v),-1))\n # r=BA−AB, same-axis D formula with prefix. D_{k+l} − e^{ik/2} D_l etc.\n b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu\n def key(a,c):return (ALL^a,a,ALL^c,c)\n dk={key(b|s,b):1/(2j*np.sin(k[...,mu]/2)),key(b,b):-1/(2j*np.sin(k[...,mu]/2))}\n dl={key(b,b|s):1/(2j*np.sin(l[...,mu]/2)),key(b,b):-1/(2j*np.sin(l[...,mu]/2))}\n dkl={key(b|s,b|s):1/(2j*np.sin((k[...,mu]+l[...,mu])/2)),key(b,b):-1/(2j*np.sin((k[...,mu]+l[...,mu])/2))}\n ab=add((dkl,1/np.expm1(1j*k[...,mu])+.5),(dl,-np.exp(1j*k[...,mu]/2)/np.expm1(1j*k[...,mu])))\n ba=add((dkl,1/np.expm1(1j*l[...,mu])+.5),(dk,-np.exp(1j*l[...,mu]/2)/np.expm1(1j*l[...,mu])))\n return add((ba,1),(ab,-1))\ndef meanZ(A,k,l,w):\n out=defaultdict(complex)\n for (ax,az,bx,bz),v in A.items():\n  wt=1\n  for i in range(4):wt=wt*MOM[int(w is w0),i,(az>>i)&1,(bz>>i)&1]\n  out[ax,0,bx,0]+=v*wt\n return dict(out)\ndef meanX(A,k,l,w):\n out=0j\n for (ax,az,bx,bz),v in A.items():\n  assert az==bz==0\n  wt=1\n  for i in range(4):wt=wt*MOM[int(w is w0),i,(ax>>i)&1,(bx>>i)&1]\n  out+=v*wt\n return out\ndef moveXZ(A):return {(0,ax,0,bx):v for(ax,az,bx,bz),v in A.items()}\ndef q2v(k,l,mu,nu,rho,rooted=False):\n global MOM\n freq=k[..., :,None,None]*np.arange(2)[None,:,None]+l[..., :,None,None]*np.arange(2)[None,None,:]\n freq=(freq+pi)%(2*pi)-pi\n uni=np.sinc(n*freq/(2*pi))/np.sinc(freq/(2*pi)); wei=(np.sinc(L*freq/(2*pi))/np.sinc(freq/(2*pi)))**J\n MOM=np.moveaxis(np.stack([uni,wei],axis=-4),(-4,-3,-2,-1),(0,1,2,3))\n def fm(k,mu,which):\n  A=add(*[(first_path(k,mu,o,which),1/24)for o in perms]);return add((meanZ(A,k0,l0,np.ones(n)/n),-1)),A\n global k0,l0;k0,l0=k,l\n a,u=fm(k,mu,0);b,v=fm(l,nu,1)\n r=add(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])\n br=add((meanZ(add((r,1),(mul(u,moveXZ(b)),1),(mul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))\n za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)\n Z={(0,0,0,0):1}\n ac=add((a,1),(Z,za));bc=add((b,1),(Z,zb));brc=add((br,1),(Z,zab),(b,-za),(a,zb))\n pa=np.exp(1j*k[...,rho]*L);pb=np.exp(1j*l[...,rho]*L)\n def D(k):return np.expm1(1j*k*L)/(2j*np.sin(k/2))\n x={(ALL,0,0,0):D(k[...,rho])}if mu==rho else {}\n y={(0,0,ALL,0):D(l[...,rho])}if nu==rho else {}\n if mu==nu==rho:\n  ka=k[...,rho];la=l[...,rho];d=D(ka+la)\n  rc={(ALL,0,ALL,0):(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)}\n else:rc={}\n AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))\n Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))\n qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)\n if rooted:\n  ar=sum(ac.values());br1=sum(bc.values());br2=sum(brc.values())\n  # (-h) Q (h' translated), including vector cross products\n  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)\n return q2,qa,qb\n\n\ndef q2pair_all(k,l,a,b,rooted=False):\n global MOM\n freq=k[..., :,None,None]*np.arange(2)[None,:,None]+l[..., :,None,None]*np.arange(2)[None,None,:]\n freq=(freq+pi)%(2*pi)-pi\n uni=np.sinc(n*freq/(2*pi))/np.sinc(freq/(2*pi));wei=(np.sinc(L*freq/(2*pi))/np.sinc(freq/(2*pi)))**J\n MOM=np.moveaxis(np.stack([uni,wei],axis=-4),(-4,-3,-2,-1),(0,1,2,3))\n mua=[mu for mu in range(4)if np.any(a[...,mu])];mub=[nu for nu in range(4)if np.any(b[...,nu])]\n u=add(*[(first_path(k,mu,o,0),a[...,mu]/24)for o in perms for mu in mua])\n v=add(*[(first_path(l,nu,o,1),b[...,nu]/24)for o in perms for nu in mub])\n aa=add((meanZ(u,k,l,np.ones(n)/n),-1));bb=add((meanZ(v,k,l,np.ones(n)/n),-1))\n rr=add(*[(second_path(k,l,mu,nu,o),a[...,mu]*b[...,nu]/24)for o in perms for mu in mua for nu in mub])\n br=add((meanZ(add((rr,1),(mul(u,moveXZ(bb)),1),(mul(v,moveXZ(aa)),-1)),k,l,np.ones(n)/n),-1))\n za=-meanX(aa,k,l,w0);zb=-meanX(bb,k,l,w0);zab=-meanX(br,k,l,w0)\n Z={(0,0,0,0):1}\n ac=add((aa,1),(Z,za));bc=add((bb,1),(Z,zb));brc=add((br,1),(Z,zab),(bb,-za),(aa,zb))\n out=[]\n for rho in range(4):\n  pa=np.exp(1j*k[...,rho]*L);pb=np.exp(1j*l[...,rho]*L)\n  def D(t):return np.expm1(1j*t*L)/(2j*np.sin(t/2))\n  x={(ALL,0,0,0):D(k[...,rho])*a[...,rho]};y={(0,0,ALL,0):D(l[...,rho])*b[...,rho]}\n  ka=k[...,rho];la=l[...,rho];d=D(ka+la)\n  rc={(ALL,0,ALL,0):a[...,rho]*b[...,rho]*((d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka))}\n  AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))\n  Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))\n  qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)\n  if rooted:\n   ar=sum(ac.values());br1=sum(bc.values());br2=sum(brc.values())\n   q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)\n  out.append(q2)\n return np.stack(out,axis=-1)\n\nfrom math import pi\nfrom functools import lru_cache\nL=3;J=6;kappa=1.;M=9\n@lru_cache(None)\ndef aliases(M):return np.array(list(it.product(range(-(M//2),M//2+1),repeat=4)))\ndef w(x,M=L,pow=1):return (np.sinc(M*x/(2*pi))/np.sinc(x/(2*pi)))**pow\ndef f1(p,M):\n aa=aliases(M);q=(p+2*pi*aa)/M;B=w(q,M,1);b=np.prod(B,axis=1);f=M*b[:,None]**J*B*(-1.)**aa;return q,b,f\ndef gcov(p,M):\n q,b,f=f1(p,M);d=np.sum((2*np.sin(q/2))**2,axis=1);out=np.sum(f*f/d[:,None],axis=0)/M**4;w0=1\n while w0<M:\n  _,_,ff=f1(p,w0);out+=np.sum(ff*ff,axis=0)/(kappa*w0**4);w0*=L\n return out\ndef Kdiag(p,M,base=False):\n gi=1/gcov(p,M);q=np.exp(1j*p)-1 if base else 2*np.sin(p/2);return np.diag(gi)-np.outer(gi*q,(gi*q).conj())/np.vdot(q,gi*q)\n\n\ndef A0all(p,M):\n q,b,f=f1(p,L);G=np.array([gcov(x,M)for x in q]);G0=gcov(p,M*L);d=1/G0;pc=2*np.sin(p/2);rho=np.dot(d,pc**2);K=Kdiag(p,M*L)\n bj=b**J;Gs=G.mean(axis=1);El=bj*Gs/np.sum(bj*bj*Gs)\n A=L**-4*(G*f)[:,:,None]*K[None,:,:]+(2*np.sin(q/2)*El[:,None])[:,:,None]*(d*pc)[None,None,:]/rho\n return q,A,f\n\n# Gauge data definitions overwrite J,L consistently, prescribed local patch retained n/w0.\ndef plaq(mu,nu):\n e=np.eye(4);return [(mu,e[mu]/2,1),(nu,e[mu]+e[nu]/2,1),(mu,e[nu]+e[mu]/2,-1),(nu,e[nu]/2,-1)]\ndef priceCubicVec(links,K,A):\n out=0j\n for pos in it.combinations(range(len(links)),3):\n  for pp in it.permutations(range(3)):\n   sign=(-1)**sum(pp[i]>pp[j]for i in range(3)for j in range(i+1,3))\n   v=-sign\n   for j,a in zip(pos,pp):\n    d,x,h=links[j]\n    v=v*h*A[a][...,d]*np.exp(1j*np.einsum('...i,i->...',K[a],x))\n   out=out+v\n return out\nal=np.array(list(it.product(range(-L//2+1,L//2+1),repeat=4)))\nassert len(al)==L**4\nidx={tuple(a):i for i,a in enumerate(al)}\nm3=np.array([[idx[tuple((-a-b+L//2)%L-L//2)]for b in al]for a in al])\ndef Tout(p,b,M=1):\n K=[];A=[];D=[]\n for i in range(3):\n  qi,aa,f=A0all(p[i],M);K.append(qi);A.append(aa@b[i]);D.append(np.exp(1j*p[i]/2)*(Kdiag(p[i],M*L)@b[i])/kappa)\n # exact fine alias total zero modulo 2pi.\n assert np.max(abs(np.exp(1j*(K[0][:,None,:]+K[1][None,:,:]+K[2][m3]))-1))<1e-12\n Kx=[K[0][:,None,:],K[1][None,:,:],K[2][m3]]\n Ax=[A[0][:,None,:],A[1][None,:,:],A[2][m3]]\n inp=L**4*sum(np.sum(priceCubicVec(plaq(i,j),Kx,Ax))for i,j in it.combinations(range(4),2))\n Q={}\n for i,j in ((0,1),(0,2),(1,2)):\n  Q[i,j]=np.sum(q2pair_all(K[i][:,None,:],K[j][None,:,:],A[i][:,None,:],A[j][None,:,:],False),axis=(0,1))\n noi=-kappa*(D[0]@Q[1,2]-D[1]@Q[0,2]+D[2]@Q[0,1])\n return inp+noi,inp,noi\n\nfrom scipy.linalg import block_diag\nal=aliases(L);R=len(al);N=4*len(al);idx={tuple(a):i for i,a in enumerate(al)};perms=list(it.permutations(range(4)))\ndef blockcov(p,M):\n q=(p+2*pi*al)/L;q1=np.exp(1j*q)-1;qp=np.exp(1j*p)-1;ws=w(q,L,J);u=w(q,(2*J+6)*L+1,1);b=np.prod(ws,axis=1);e=np.exp(1j*np.arange(L)[:,None,None]*q[None]).sum(axis=0);psi=np.zeros((R,4),complex)\n for perm in perms:\n  for t,i in enumerate(perm):\n   bef=perm[:t];succ=perm[t+1:];pref=np.prod(u[:,bef],axis=1)if bef else np.ones(R);aft=np.prod(ws[:,succ],axis=1)if succ else np.ones(R);rr=(u[:,i]-1)/q1[:,i];tt=(u[:,i]-ws[:,i])/q1[:,i];psi[:,i]+=pref*(tt*aft-rr)/len(perms)\n Q=np.concatenate([L**-2*(np.diag(b[a]*e[a])+np.outer(qp,psi[a]))for a in range(R)],axis=1);K=block_diag(*[Kdiag(qi,M,True)for qi in q]);D=np.kron(L**-2*np.exp(1j*al@q.T),np.eye(4));bad=set()\n for z in al:\n  if not np.any(z):continue\n  i=next(i for i in range(3,-1,-1)if z[i]!=0);parent=z.copy();parent[i]-=np.sign(z[i]);base=parent if z[i]>0 else z;bad.add(4*idx[tuple(base)]+i)\n live=[i for i in range(N)if i not in bad];B=D.conj().T[:,live];H=B.conj().T@(K+kappa*Q.conj().T@Q)@B;C=B@np.linalg.solve(H,B.conj().T);ph=np.exp(-1j*q.reshape(-1)/2);Qm=np.exp(-1j*p/2)[:,None]*Q*ph[None,:].conj();Cm=ph[:,None]*C*ph[None,:].conj();return Cm,Qm,psi\n\ndef rootMean(p,M):\n q,A0,f=A0all(p,M);Cm,Qm,psi=blockcov(p,M)\n Atr=(L**-2*kappa*Cm@Qm.conj().T).reshape(len(al),4,4)\n return q,A0,Atr,Cm,Qm,psi\n\nm3=np.array([[idx[tuple((-a-b+L//2)%L-L//2)]for b in al]for a in al])\ndef rootMixed(p,b,M=1):\n # p[0],p[1] coarse momenta of fine fluctuations; p[2] external coarse wave.\n qa,A0a,Atra,Ca,Qa,_=rootMean(p[0],M);qb,A0b,Atrb,Cb,Qb,_=rootMean(p[1],M);qc,A0c,Atrc,Cc,Qc,_=rootMean(p[2],M)\n v=Atrc@b;D=np.exp(1j*p[2]/2)*(Kdiag(p[2],M*L)@b)/kappa\n qa1=(np.exp(1j*p[0]/2)[:,None]*Qa).T.reshape(R,4,4);qb1=(np.exp(1j*p[1]/2)[:,None]*Qb).T.reshape(R,4,4)\n Kx=[qa[:,None,:],qb[None,:,:],qc[m3]]\n assert np.max(abs(np.exp(1j*(Kx[0]+Kx[1]+Kx[2]))-1))<1e-12\n # Q2 with external mean, sum external aliases; internal basis normalized L^-2.\n EA=np.zeros((R,4,4),complex);EB=np.zeros_like(EA)\n for mu in range(4):\n  av=np.broadcast_to(np.eye(4)[mu],(R,1,4))\n  EA[:,mu,:]=L**-2*np.sum(q2pair_all(qa[:,None,:],qc[None,:,:],av,v[None,:,:],True),axis=1)\n  EB[:,mu,:]=L**-2*np.sum(q2pair_all(qb[:,None,:],qc[None,:,:],av,v[None,:,:],True),axis=1)\n # all pair native base & noise in normalized alias coordinates\n base=np.zeros((R,4,R,4),complex);noise=np.zeros_like(base)\n for mu,nu in it.product(range(4),repeat=2):\n  av=np.broadcast_to(np.eye(4)[mu],(R,1,4));bv=np.broadcast_to(np.eye(4)[nu],(1,R,4))\n  AB=L**-4*q2pair_all(qa[:,None,:],qb[None,:,:],av,bv,True)\n  Ax=[av,bv,v[m3]]\n  base[:,mu,:,nu]=sum(priceCubicVec(plaq(i,j),Kx,Ax)for i,j in it.combinations(range(4),2))\n  noise[:,mu,:,nu]=kappa*(qa1[:,mu,:]@EB[:,nu,:].T-EA[:,mu,:]@qb1[:,nu,:].T-np.einsum('f,ijf->ij',D,AB))\n return base.reshape(N,N),noise.reshape(N,N),(qa,qb,Ca,Cb,Qa,Qb,Atrc)\n",G);exec("import numpy as np,itertools as it\nfrom math import pi\nfrom scipy.linalg import expm,block_diag\nG=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)\nI=np.eye(4,dtype=complex);Gamma=np.diag([1,1,-1,-1]);L=3;j=4\nal=np.array(list(it.product(range(-1,2),repeat=4)));R=len(al);N=4*R;plus=np.array([4*l+i for l in range(R)for i in (0,1)]);minus=np.array([4*l+i for l in range(R)for i in (2,3)])\nperms=list(it.permutations(range(4)))\n\nfrom functools import lru_cache\nJ=6;kappa=1.;Cspin=np.array([[0,1],[-1,0]],complex);planes=list(it.combinations(range(4),2));GG=np.array([(G[i]@G[j])[2:,2:]for i,j in planes])\n@lru_cache(None)\ndef aliases(M):return np.array(list(it.product(range(-(M//2),M//2+1),repeat=4)))\ndef w(x,M=L,pow=j):return (np.sinc(M*x/(2*pi))/np.sinc(x/(2*pi)))**pow\ndef graph(q,M):\n aa=aliases(M);out=[];step=max(1,500000//len(aa))\n for i in range(0,len(q),step):\n  kk=(q[i:i+step,None,:]+2*pi*aa[None,:,:])/M;b=np.prod(w(kk,M),axis=-1);sn=np.sin(kk);k=3-np.sum(np.cos(kk),axis=-1);om=np.sqrt(k*k+np.sum(sn*sn,axis=-1));den=np.where(k<0,np.sum(sn*sn,axis=-1)/(om-k),om+k);out.append(np.sum(b[:,:,None]**2*sn/den[:,:,None],axis=1)/M)\n return np.concatenate(out)\ndef band(q,M):\n v=graph(q,M);return (I+Gamma@((1-np.sum(v*v,axis=1))[:,None,None]*I+2j*np.einsum('ni,ijk->njk',v,G))/(1+np.sum(v*v,axis=1))[:,None,None])/2\n@lru_cache(None)\ndef flat(pt,M):\n p=np.array(pt);q=(p+2*pi*al)/L;proj=band(q,M);P=block_diag(*proj);H=band(p[None,:],M*L)[0];t=L**(-.5)*np.prod(w(q),axis=1);S=np.concatenate([x*I for x in t],axis=1)\n AF=np.vstack([np.eye(N)[plus],S[2:,:]]);AG=np.vstack([S.conj().T[plus,:],I[2:,:]]);Z=AF@P@AF.conj().T+AG@(I-H)@AG.conj().T;iv=np.linalg.inv(Z);K=P@AF.conj().T@iv;T=(I-H)@AG.conj().T@iv;return q,proj,P,H,S,AF,AG,K,T,K@AF,K@AG@H,T@AF\ndef pathco(q,k,mu):\n den=np.expm1(1j*k[mu]);f=np.zeros(len(q),complex)\n for perm in perms:\n  a=perm.index(mu);bef=perm[:a];aft=perm[a+1:]\n  val=(w(q[:,mu]+k[mu])-w(q[:,mu]))/den\n  if bef:val*=np.prod(w(q[:,bef]+k[list(bef)]),axis=1)\n  if aft:val*=np.prod(w(q[:,aft]),axis=1)\n  f+=val\n return f/24*L**(-.5)*np.exp(1j*k[mu]/2)\ndef covP(q,k,mu,M):\n acc=np.zeros((len(q),4,4),complex);before={}\n for perm in perms:\n  bef=tuple(sorted(perm[:perm.index(mu)]));before[bef]=before.get(bef,0)+1\n for bef,count in before.items():\n  shift=np.zeros(4);shift[list(bef)]=k[list(bef)]\n  z=q+shift;z2=z.copy();z2[:,mu]+=k[mu]\n  acc+=count*(band(z2,M)-band(z,M))\n return acc/24*np.exp(1j*k[mu]/2)/np.expm1(1j*k[mu])\n\ndef deriv(p,k,mu,M):\n a=flat(tuple(p),M);b=flat(tuple(p+L*k),M);q,proj,P,H,S,AF,AG,K,T,Mgr,Eh,Ep=a;qp,projp,Pp,Hp,Sp,AFp,AGp,Kp,Tp,Mp,Ehp,Epp=b\n vp=covP(q,k,mu,M);dp=projp@vp@(I-proj)+(I-projp)@vp@proj;dB=(np.eye(N)-Pp)@block_diag(*dp)@P\n ds=np.concatenate([x*I for x in pathco(q,k,mu)],axis=1);dsrev=np.concatenate([x*I for x in pathco(qp,-k,mu)],axis=1)\n dAF=np.vstack([np.zeros((len(plus),N),complex),ds[2:,:]]);dAG=np.vstack([(-dsrev.conj().T)[plus,:],np.zeros((2,4),complex)])\n return Epp@dB@Eh+Tp@(dAF@Eh-dAG@H),(np.eye(N)-Mp)@dB@Mgr+Kp@dAF@(np.eye(N)-Mgr)-Kp@dAG@Ep\ndef clov(q,A):\n d=2*np.sin(q/2);return np.array([1j*np.cos(q[...,i]/2)*np.cos(q[...,j2]/2)*(d[...,i]*A[...,j2]-d[...,j2]*A[...,i])for i,j2 in planes]).T\ndef z0(p,A,M):\n q,b,f=f1(p,M);d=np.sum((2*np.sin(q/2))**2,axis=1);pot=f*(Kdiag(p,M)@A)[None,:]/d[:,None]/M**2;F=clov(q,pot);Fc=clov(p,A)\n sn=np.sin(q);k=3-np.sum(np.cos(q),axis=1);om=np.sqrt(k*k+np.sum(sn*sn,axis=1));v=sn/np.where(k<0,np.sum(sn*sn,axis=1)/(om-k),om+k)[:,None];V=np.sum(b[:,None]**(2*j)*v,axis=0)/M\n X=-1j*np.einsum('ni,iab->nab',v,G[:,2:,:2]);Xc=-1j*np.einsum('i,iab->ab',V,G[:,2:,:2]);S=b[:,None,None]**j/M*(X@np.linalg.inv(Xc))\n return np.einsum('ni,iab,nbc->ac',F,Cspin[None]@GG,S)-np.sum(np.linalg.det(S))*(Cspin@np.einsum('i,iab->ab',Fc,GG))\n# shared constants L=3,j=4,J=6,kappa=1, R=L**4,N=4*R, al centered aliases\n# fixed Pco=(.51,.39,.33,.21), ks=(Pco+2*pi*al)/L\nidx={tuple(x):i for i,x in enumerate(al)}\ndef ridx(x):return idx[tuple((x+L//2)%L-L//2)]\nzero=ridx(np.zeros(4,dtype=int));sl=slice(4*zero,4*zero+4)\ndef before_count(mu):\n out={}\n for perm in perms:\n  bef=tuple(sorted(perm[:perm.index(mu)]));out[bef]=out.get(bef,0)+1\n return out\nbefore=[before_count(mu)for mu in range(4)]\ndef f1(p,M):\n aa=aliases(M);q=(p+2*pi*aa)/M;B=w(q,M,1);b=np.prod(B,axis=1);f=M*b[:,None]**J*B*(-1.)**aa;return q,b,f\ndef gcov(p,M):\n q,b,f=f1(p,M);d=np.sum((2*np.sin(q/2))**2,axis=1);out=np.sum(f*f/d[:,None],axis=0)/M**4;w0=1\n while w0<M:\n  _,_,ff=f1(p,w0);out+=np.sum(ff*ff,axis=0)/(kappa*w0**4);w0*=L\n return out\ndef Kdiag(p,M,base=False):\n gi=1/gcov(p,M);q=np.exp(1j*p)-1 if base else 2*np.sin(p/2);return np.diag(gi)-np.outer(gi*q,(gi*q).conj())/np.vdot(q,gi*q)\ndef blockcov(p,M):\n q=(p+2*pi*al)/L;q1=np.exp(1j*q)-1;qp=np.exp(1j*p)-1;ws=w(q,L,J);u=w(q,(2*J+6)*L+1,1);b=np.prod(ws,axis=1);e=np.exp(1j*np.arange(L)[:,None,None]*q[None]).sum(axis=0);psi=np.zeros((R,4),complex)\n for perm in perms:\n  for t,i in enumerate(perm):\n   bef=perm[:t];succ=perm[t+1:];pref=np.prod(u[:,bef],axis=1)if bef else np.ones(R);aft=np.prod(ws[:,succ],axis=1)if succ else np.ones(R);rr=(u[:,i]-1)/q1[:,i];tt=(u[:,i]-ws[:,i])/q1[:,i];psi[:,i]+=pref*(tt*aft-rr)/len(perms)\n Q=np.concatenate([L**-2*(np.diag(b[a]*e[a])+np.outer(qp,psi[a]))for a in range(R)],axis=1);K=block_diag(*[Kdiag(qi,M,True)for qi in q]);D=np.kron(L**-2*np.exp(1j*al@q.T),np.eye(4));bad=set()\n for z in al:\n  if not np.any(z):continue\n  i=next(i for i in range(3,-1,-1)if z[i]!=0);parent=z.copy();parent[i]-=np.sign(z[i]);base=parent if z[i]>0 else z;bad.add(4*idx[tuple(base)]+i)\n live=[i for i in range(N)if i not in bad];B=D.conj().T[:,live];H=B.conj().T@(K+kappa*Q.conj().T@Q)@B;C=B@np.linalg.solve(H,B.conj().T);ph=np.exp(-1j*q.reshape(-1)/2);return ph[:,None]*C*ph[None,:].conj()\ndef Amean(q,A,M):\n p=L*q;_,_,f=f1(p,L);return L**-4*gcov(q,M)*f[zero]*(Kdiag(p,M*L)@A)\ndef allW(ph,Pco):\n a=flat(tuple(ph),3);b=flat(tuple(ph-Pco),3);q,proj,P,H,S,AF,AG,K,T,Mgr,Eh,Ep=a;qp,projp,Pp,Hp,Sp,AFp,AGp,Kp,Tp,Mp,Ehp,Epp=b\n table={}\n for bits in it.product((0,1),repeat=4):\n  table[tuple(i for i in range(4)if bits[i])]=band(q-np.array(bits)*Pco/L,3)\n YY=[]\n for m,kplus in enumerate(ks):\n  k=-kplus;mv=al[m];perm=np.array([ridx(l-mv)for l in al]);po=projp[perm];ep=Epp.reshape(4,R,4).transpose(1,0,2)[perm];eh=Eh.reshape(R,4,4)\n  def mixed(bef):\n   sh=np.zeros(4,dtype=int);sh[list(bef)]=mv[list(bef)]\n   return table[bef][[ridx(l-sh)for l in al]]\n  for mu in range(4):\n   acc=np.zeros((R,4,4),complex)\n   for bef,count in before[mu].items():acc+=count*(mixed(tuple(sorted(bef+(mu,))))-mixed(bef))\n   vp=acc/24*np.exp(1j*k[mu]/2)/np.expm1(1j*k[mu]);db=(I-po)@vp@proj\n   pterm=np.sum(ep@db@eh,axis=0)\n   ds=np.concatenate([x*I for x in pathco(q,k,mu)],axis=1);dsrev=np.concatenate([x*I for x in pathco(qp,-k,mu)],axis=1)\n   dAF=np.vstack([np.zeros((len(plus),N),complex),ds[2:,:]]);dAG=np.vstack([(-dsrev.conj().T)[plus,:],np.zeros((2,4),complex)])\n   YY.append(pterm+Tp@(dAF@Eh-dAG@H))\n  if m in [zero,ridx(np.array([1,0,0,0]))]:\n   chk=deriv(ph,k,1,3)[0];err=np.linalg.norm(YY[-3]-chk)/np.linalg.norm(chk);assert err<1e-9\n return np.array(YY)\n\n\ndef dbox(x,M=L):\n B=w(x,M,1);s=np.sin(x/2);out=np.divide(np.cos(M*x/2)-B*np.cos(x/2),2*s,out=np.zeros_like(x),where=np.abs(s)>1e-10)\n return out\ndef bandd(q,M,mu):\n aa=aliases(M);vs=[];dvs=[];step=max(1,250000//len(aa))\n for i in range(0,len(q),step):\n  kk=(q[i:i+step,None,:]+2*pi*aa[None,:,:])/M; B=w(kk,M,1);bs=np.prod(B,axis=-1);bw=bs**(2*j)\n  bd=(2*j/M)*B[:,:,mu]**(2*j-1)*dbox(kk[:,:,mu],M)*np.prod(np.delete(B,mu,axis=2)**(2*j),axis=-1)\n  sn=np.sin(kk);cs=np.cos(kk);W=3-np.sum(cs,axis=-1);ss=np.sum(sn*sn,axis=-1);om=np.sqrt(W*W+ss);omd=(W*sn[:,:,mu]+sn[:,:,mu]*cs[:,:,mu])/om;Wd=sn[:,:,mu]\n  den=np.where(W<0,ss/(om-W),om+W)\n  dend=np.where(W<0,(2*sn[:,:,mu]*cs[:,:,mu]*(om-W)-ss*(omd-Wd))/(om-W)**2,omd+Wd)\n  v=sn/den[:,:,None];dv=-sn*dend[:,:,None]/den[:,:,None]**2;dv[:,:,mu]+=cs[:,:,mu]/den;dv/=M\n  vs.append(np.sum(bw[:,:,None]*v,axis=1)/M);dvs.append(np.sum(bd[:,:,None]*v+bw[:,:,None]*dv,axis=1)/M)\n v=np.concatenate(vs);dv=np.concatenate(dvs);vv=np.sum(v*v,axis=1);vd=2*np.sum(v*dv,axis=1)\n Q=(1-vv)[:,None,None]*I+2j*np.einsum('ni,ijk->njk',v,G)\n dQ=-vd[:,None,None]*I+2j*np.einsum('ni,ijk->njk',dv,G)\n return Gamma@(dQ/(1+vv)[:,None,None]-Q*vd[:,None,None]/(1+vv)[:,None,None]**2)/2\ndef covP(q,k,mu,M):\n acc=np.zeros((len(q),4,4),complex)\n for bef,count in before[mu].items():\n  shift=np.zeros(4);shift[list(bef)]=k[list(bef)];z=q+shift\n  if abs(k[mu])<1e-12:acc+=count*bandd(z,M,mu)/1j\n  else:\n   z2=z.copy();z2[:,mu]+=k[mu];acc+=count*(band(z2,M)-band(z,M))*np.exp(1j*k[mu]/2)/np.expm1(1j*k[mu])\n return acc/24\ndef pathco(q,k,mu):\n f=np.zeros(len(q),complex)\n for perm in perms:\n  a=perm.index(mu);bef=perm[:a];aft=perm[a+1:]\n  if abs(k[mu])<1e-12:val=j*w(q[:,mu],L,j-1)*dbox(q[:,mu],L)/1j\n  else:val=(w(q[:,mu]+k[mu])-w(q[:,mu]))/np.expm1(1j*k[mu])*np.exp(1j*k[mu]/2)\n  if bef:val*=np.prod(w(q[:,bef]+k[list(bef)]),axis=1)\n  if aft:val*=np.prod(w(q[:,aft]),axis=1)\n  f+=val\n return f/24*L**(-.5)\n\n_band=band;_bandd=bandd\ndef band(q,M):\n # exact free band at effective zero momentum, independent of M.\n q=np.asarray(q);qq=(q+np.pi)%(2*np.pi)-np.pi;good=np.linalg.norm(qq,axis=1)>1e-12\n out=np.broadcast_to((I-Gamma)/2,(len(q),4,4)).copy().astype(complex)\n if np.any(good):out[good]=_band(q[good],M)\n return out\ndef bandd(q,M,mu):\n q=np.asarray(q);qq=(q+np.pi)%(2*np.pi)-np.pi;good=np.linalg.norm(qq,axis=1)>1e-12\n out=np.broadcast_to(1j*Gamma@G[mu]/2,(len(q),4,4)).copy()\n if np.any(good):out[good]=_bandd(q[good],M,mu)\n return out\ndef dslot(q,qp,k,mu):\n ds=np.concatenate([x*I for x in pathco(q,k,mu)],axis=1)\n dsrev=np.concatenate([x*I for x in pathco(qp,-k,mu)],axis=1)\n return ds,dsrev,-dsrev.conj().T,-ds.conj().T\ndef external_deriv(p,k,M,Aco):\n a=flat(tuple(p),M);b=flat(tuple(p+L*k),M)\n q,proj,P,H,S,AF,AG,K,T,Mgr,Eh,Ep=a;qp,projp,Pp,Hp,Sp,AFp,AGp,Kp,Tp,Mp,Ehp,Epp=b\n Z=AF@P@AF.conj().T+AG@(I-H)@AG.conj().T;iv=np.linalg.inv(Z)\n dP=np.zeros((N,N),complex);dAF=np.zeros_like(AF);dAG=np.zeros_like(AG);dAFd=np.zeros_like(AF.conj().T);dAGd=np.zeros_like(AG.conj().T);dH=np.zeros((4,4),complex)\n Af=Amean(k,Aco,M)\n for mu in range(4):\n  if abs(Af[mu])>1e-14:\n   vp=covP(q,k,mu,M);dp=projp@vp@(I-proj)+(I-projp)@vp@proj;dP+=Af[mu]*block_diag(*dp)\n   ds,dsrev,dsd,dsrevd=dslot(q,qp,k,mu)\n   dAF+=Af[mu]*np.vstack([np.zeros((len(plus),N),complex),ds[2:,:]])\n   dAG+=Af[mu]*np.vstack([dsd[plus,:],np.zeros((2,4),complex)])\n   dAFd+=Af[mu]*np.hstack([np.zeros((N,len(plus)),complex),dsd[:,2:]])\n   dAGd+=Af[mu]*np.hstack([ds[:,plus],np.zeros((4,2),complex)])\n  if abs(Aco[mu])>1e-14:\n   vh=covP(p[None,:],L*k,mu,M*L)[0];dH+=Aco[mu]*(Hp@vh@(I-H)+(I-Hp)@vh@H)\n # δAF† from reverse perturbation: upper block constant0, lower δS† select coarse minus.\n # δAG† from reverse δS (fine -> coarse) select fine plus. Yes.\n dZ=dAF@P@AF.conj().T+AFp@dP@AF.conj().T+AFp@Pp@dAFd+dAG@(I-H)@AG.conj().T-AGp@dH@AG.conj().T+AGp@(I-Hp)@dAGd\n dK=dP@AF.conj().T@iv+Pp@dAFd@iv-Kp@dZ@iv\n dM=dK@AF+Kp@dAF\n dEh=dK@AG@H+Kp@dAG@H+Kp@AGp@dH\n dMH=Ehp@dH@Ep\n return dM,dEh,dMH\n\ndef allEh(p0,p1,M):\n a=flat(tuple(p0),M);b=flat(tuple(p1),M);q,proj,P,H,S,AF,AG,K,T,Mgr,Eh,Ep=a;qp,projp,Pp,Hp,Sp,AFp,AGp,Kp,Tp,Mp,Ehp,Epp=b\n shift=p1-p0\n table={}\n for bits in it.product((0,1),repeat=4):\n  table[tuple(i for i in range(4)if bits[i])]=band(q+np.array(bits)*shift/L,M)\n out=[]\n for m,kv in enumerate((shift+2*pi*al)/L):\n  mv=al[m];perm=np.array([ridx(l+mv)for l in al]);po=projp[perm]\n  def mixed(bef):\n   sh=np.zeros(4,dtype=int);sh[list(bef)]=mv[list(bef)]\n   return table[bef][[ridx(l+sh)for l in al]]\n  for mu in range(4):\n   acc=np.zeros((R,4,4),complex)\n   for bef,count in before[mu].items():acc+=count*(mixed(tuple(sorted(bef+(mu,))))-mixed(bef))\n   if M==1:\n    sn=np.sin(q);km=3-np.sum(np.cos(q),axis=1);om=np.sqrt(km*km+np.sum(sn*sn,axis=1));qout=q+kv;so=np.sin(qout);ko=3-np.sum(np.cos(qout),axis=1);oo=np.sqrt(ko*ko+np.sum(so*so,axis=1));dh=Gamma@(np.cos(q[:,mu]+kv[mu]/2)[:,None,None]*G[mu]-1j*np.sin(q[:,mu]+kv[mu]/2)[:,None,None]*I);dp=(po@dh@(I-proj)+(I-po)@dh@proj)/(oo+om)[:,None,None]\n   else:\n    vp=acc/24*np.exp(1j*kv[mu]/2)/np.expm1(1j*kv[mu]);dp=po@vp@(I-proj)+(I-po)@vp@proj\n   V=np.zeros((R,4,4),complex);V[perm]=dp@Eh.reshape(R,4,4);V=V.reshape(N,4)\n   ds=np.concatenate([x*I for x in pathco(q,kv,mu)],axis=1)\n   dsrev=np.concatenate([x*I for x in pathco(qp,-kv,mu)],axis=1)\n   dAF=np.vstack([np.zeros((len(plus),N),complex),ds[2:,:]])\n   dAG=np.vstack([(-dsrev.conj().T)[plus,:],np.zeros((2,4),complex)])\n   dEh=(np.eye(N)-Mp)@V+Kp@(dAG@H-dAF@Eh)\n   out.append(dEh)\n  if m==zero:\n   # direct full derivative at same p0 and k=shift/L, with coarse H held fixed (modify standalone formula)\n   pass\n return np.array(out)\n",S)

L=3;R=81;N=324;al=G['al'];idx=G['idx'];rid=S['ridx'];planes=S['planes'];GG=S['GG'];Cspin=S['Cspin']
# clover rooted stencil oriented four quadrants, midpoint phases.
def clover_paths(mu,nu):
 e=np.eye(4)
 for a,b in it.product((-1,1),repeat=2):
  yield a*b,[(mu,a*e[mu]/2,a),(nu,a*e[mu]+b*e[nu]/2,b),(mu,b*e[nu]+a*e[mu]/2,-a),(nu,b*e[nu]/2,-b)]
def clover2(k,l,mu,nu,i,j):
 r=0j
 for sg,links in clover_paths(i,j):
  for a,(d,x,h)in enumerate(links):
   for b,(e,y,t)in enumerate(links):
    if a!=b and d==mu and e==nu:r=r+sg/4*(1 if a>b else -1)*h*t*np.exp(1j*(np.einsum('...k,k->...',k,x)+np.einsum('...k,k->...',l,y)))
 return r
def clover1(k,mu,i,j):
 return sum(sg/4*sum(h*np.exp(1j*k@x)for d,x,h in ls if d==mu)for sg,ls in clover_paths(i,j))
# scalar source raw F_ij lambda hole row in same fixed gamma conventions.
def sourceA1(P,Q,p,M):
 # A1 gauge modes at -P,-Q; output coarse spin momentum -p, p+P+Q=0.
 pa=-P;pb=-Q;p0=-p
 qa=(pa+2*np.pi*al)/L;qb=(pb+2*np.pi*al)/L
 ellA=np.array([[Cspin@np.einsum('i,iab->ab',S['clov'](q,np.eye(4)[mu]),GG)for mu in range(4)]for q in qa])
 ellB=np.array([[Cspin@np.einsum('i,iab->ab',S['clov'](q,np.eye(4)[mu]),GG)for mu in range(4)]for q in qb])
 # first-order clover direct path check (one representative generic)
 for q in (qa[0],qb[40]):
  for mu in range(4):
   chk=np.array([clover1(q,mu,i,j)for i,j in planes]);assert np.linalg.norm(chk-S['clov'](q,np.eye(4)[mu]))<1e-12
 a=S['flat'](tuple(p0),M);H=a[3];embed=H[:,2:]@np.linalg.inv(H[2:,2:]);E0=a[-2]@embed
 dEa=S['allEh'](p0,Q,M)@embed # perturbation -P, final fine spin at Q
 dEb=S['allEh'](p0,P,M)@embed # perturbation -Q, final fine spin at P
 neg=np.array([rid(-l)for l in al])
 # source color1 × variation2: -2 col generator; source color2 × variation1: +2.
 EA=dEa.reshape(N,R,4,2)[:,neg,2:,:].reshape(R,4,R,2,2)
 EB=dEb.reshape(N,R,4,2)[:,neg,2:,:].reshape(R,4,R,2,2)
 # EB[j,nu,i] spin rows corresponding source a at alias i
 one=-2*np.einsum('imab,jnibc->imjnac',ellA,EB)+2*np.einsum('jnab,imjbc->imjnac',ellB,EA)
 # native rooted clover quadratic, color1/2 vector color3, output spin lower input alias -(l+m).
 m3=np.array([[rid(-l-m)for m in al]for l in al]);spin=E0.reshape(R,4,2)[m3,2:,:]
 two=np.zeros_like(one)
 for mu,nu in it.product(range(4),repeat=2):
  F=np.array([np.broadcast_to(clover2(qa[:,None,:],qb[None,:,:],mu,nu,i,j),(R,R))for i,j in planes])
  row=np.einsum('fij,fab->ijab',F,Cspin[None]@GG)
  two[:,mu,:,nu]=row@spin
 return L**-2*one.reshape(N,N,2,2),L**-2*two.reshape(N,N,2,2)

Gamma=S['Gamma'];I=S['I'];Gm=S['G']
def H0(q):
 q=np.asarray(q);sn=np.sin(q);m=3-np.sum(np.cos(q),axis=-1)
 return Gamma@(m[...,None,None]*I+1j*np.einsum('...i,iab->...ab',sn,Gm))
def eig(q):
 h=H0(q);w=np.sqrt((3-np.sum(np.cos(q),axis=-1))**2+np.sum(np.sin(q)**2,axis=-1));P=(I+h/w[...,None,None])/2
 return w,[I-P,P]
def dh(q,k,mu):
 return Gamma@(np.cos(q[...,mu]+k[...,mu]/2)[...,None,None]*Gm[mu]-1j*np.sin(q[...,mu]+k[...,mu]/2)[...,None,None]*I)
def d2h(q,k,l,mu,nu):
 if mu!=nu:return np.zeros(q.shape[:-1]+(4,4),complex)
 t=q[...,mu]+(k[...,mu]+l[...,mu])/2
 return -.5*Gamma@(np.cos(t)[...,None,None]*I-1j*np.sin(t)[...,None,None]*Gm[mu])
def dd2(ws,signs):
 n=sum(signs)
 if n in (0,3):return np.zeros_like(ws[0]+ws[1]+ws[2])
 if n==1:
  i=signs.index(1);j,k=[q for q in range(3)if q!=i];return 1/((ws[i]+ws[j])*(ws[i]+ws[k]))
 i=signs.index(0);j,k=[q for q in range(3)if q!=i];return -1/((ws[i]+ws[j])*(ws[i]+ws[k]))
def P2ord(q,k,l,mu,nu):
 wo,Po=eig(q+k+l);wm,Pm=eig(q+l);wi,Pi=eig(q)
 V=dh(q+l,k,mu);W=dh(q,l,nu)
 out=np.zeros_like(V)
 for a,b,c in it.product((0,1),repeat=3):
  d=dd2([wo,wm,wi],[a,b,c]);out+=d[...,None,None]*(Po[a]@V@Pm[b]@W@Pi[c])
 HH=d2h(q,k,l,mu,nu)
 out+=(Po[1]@HH@Pi[0]+Po[0]@HH@Pi[1])/(wo+wi)[...,None,None]
 return out

# exact signed one-axis moments for spin box row, all q/k/l arrays.
def W1d(q):
 n=np.arange(-4,5);ww=np.array([1.])
 for _ in range(4):ww=np.convolve(ww,np.ones(L)/L)
 return np.sum(np.exp(1j*q[...,None]*n)*ww,axis=-1)
def dn(n,k):
 m=np.rint(k/(2*np.pi));r=k-2*np.pi*m
 return (-1.)**m*n*np.exp(1j*r*n/2)*np.sinc(r*n/(2*np.pi))/np.sinc(r/(2*np.pi))
def Wd(q,k):
 n=np.arange(-4,5);ww=np.array([1.])
 for _ in range(4):ww=np.convolve(ww,np.ones(L)/L)
 return np.sum(np.exp(1j*q[...,None]*n)*ww*dn(n,k[...,None]),axis=-1)
def Wi(q,k,l):
 n=np.arange(-4,5);ww=np.array([1.])
 for _ in range(4):ww=np.convolve(ww,np.ones(L)/L)
 d=dn(n,(k+l)[...,None]);I2=(d-np.exp(1j*k[...,None]/2)*dn(n,l[...,None]))/np.expm1(1j*k[...,None])+.5*d
 return np.sum(np.exp(1j*q[...,None]*n)*ww*I2,axis=-1)
# precompute separable scalar spin row ordered S2 at all alias triples, contract covariance.
def S2contract(q,k,l,Cross,mu,nu):
 # 1d index array for each alias, centered values. q,k,l each (R,4).
 iq=al+L//2
 out=np.zeros(R,complex)
 # W tables as 3x3x3, then expand product over i,m,n. 
 tables={}
 for d in range(4):
  qd=np.unique(q[:,d])[:,None,None];kd=np.unique(k[:,d])[None,:,None];ld=np.unique(l[:,d])[None,None,:]
  for ak,al0 in it.product((0,1),repeat=2):
   z=qd+ak*kd+al0*ld
   tables[d,'w',ak,al0]=np.broadcast_to(W1d(z),(L,L,L))
  tables[d,'dk',0]=np.broadcast_to(Wd(qd,kd),(L,L,L));tables[d,'dk',1]=np.broadcast_to(Wd(qd+ld,kd),(L,L,L))
  tables[d,'dl',0]=np.broadcast_to(Wd(qd,ld),(L,L,L));tables[d,'dl',1]=np.broadcast_to(Wd(qd+kd,ld),(L,L,L))
  tables[d,'i']=np.broadcast_to(Wi(qd,kd,ld),(L,L,L))
 for perm in it.permutations(range(4)):
  # color order AB means k before l in link path, same-axis I(k,l)
  if mu!=nu and perm.index(mu)>perm.index(nu):continue
  bk=perm[:perm.index(mu)];bl=perm[:perm.index(nu)]
  z=1
  for d in range(4):
   if d==mu==nu:f=tables[d,'i']
   elif d==mu:f=tables[d,'dk',int(d in bl)]
   elif d==nu:f=tables[d,'dl',int(d in bk)]
   else:f=tables[d,'w',int(d in bk),int(d in bl)]
   z=z*f[iq[:,None,None,d],iq[None,:,None,d],iq[None,None,:,d]]
  out+=np.einsum('imn,mn->i',z,Cross,optimize=True)/24*L**(-.5)
 return out
# replace spin allEh by variant returning Y for first derivative.
src=S['allEh'];txt="def allEh(p0,p1,M):\n a=flat(tuple(p0),M);b=flat(tuple(p1),M);q,proj,P,H,S,AF,AG,K,T,Mgr,Eh,Ep=a;qp,projp,Pp,Hp,Sp,AFp,AGp,Kp,Tp,Mp,Ehp,Epp=b\n shift=p1-p0\n table={}\n for bits in it.product((0,1),repeat=4):\n  table[tuple(i for i in range(4)if bits[i])]=band(q+np.array(bits)*shift/L,M)\n out=[];ys=[]\n for m,kv in enumerate((shift+2*pi*al)/L):\n  mv=al[m];perm=np.array([ridx(l+mv)for l in al]);po=projp[perm]\n  def mixed(bef):\n   sh=np.zeros(4,dtype=int);sh[list(bef)]=mv[list(bef)]\n   return table[bef][[ridx(l+sh)for l in al]]\n  for mu in range(4):\n   acc=np.zeros((R,4,4),complex)\n   for bef,count in before[mu].items():acc+=count*(mixed(tuple(sorted(bef+(mu,))))-mixed(bef))\n   if M==1:\n    sn=np.sin(q);km=3-np.sum(np.cos(q),axis=1);om=np.sqrt(km*km+np.sum(sn*sn,axis=1));qout=q+kv;so=np.sin(qout);ko=3-np.sum(np.cos(qout),axis=1);oo=np.sqrt(ko*ko+np.sum(so*so,axis=1));dh=Gamma@(np.cos(q[:,mu]+kv[mu]/2)[:,None,None]*G[mu]-1j*np.sin(q[:,mu]+kv[mu]/2)[:,None,None]*I);dp=(po@dh@(I-proj)+(I-po)@dh@proj)/(oo+om)[:,None,None]\n   else:\n    vp=acc/24*np.exp(1j*kv[mu]/2)/np.expm1(1j*kv[mu]);dp=po@vp@(I-proj)+(I-po)@vp@proj\n   V=np.zeros((R,4,4),complex);V[perm]=dp@Eh.reshape(R,4,4);V=V.reshape(N,4)\n   ds=np.concatenate([x*I for x in pathco(q,kv,mu)],axis=1)\n   dsrev=np.concatenate([x*I for x in pathco(qp,-kv,mu)],axis=1)\n   dAF=np.vstack([np.zeros((len(plus),N),complex),ds[2:,:]])\n   dAG=np.vstack([(-dsrev.conj().T)[plus,:],np.zeros((2,4),complex)])\n   dEh=(np.eye(N)-Mp)@V+Kp@(dAG@H-dAF@Eh)\n   out.append(dEh)\n   ys.append(Tp@(AFp@V+dAF@Eh-dAG@H))\n  if m==zero:\n   # direct full derivative at same p0 and k=shift/L, with coarse H held fixed (modify standalone formula)\n   pass\n return np.array(out),np.array(ys)\n";exec(txt,S)
def contract_internal_E2(p0,P,Cm):
 M=1; a=S['flat'](tuple(p0),M);a1=S['flat'](tuple(p0-P),M)
 q,proj,PP,H,SS,AF,AG,K,T,Mgr,Eh,Ep=a
 qi,proji,Pi,Hi,Si,AFi,AGi,Ki,Ti,Mi,Ehi,Epi=a1
 neg=np.array([4*rid(-l)+mu for l in al for mu in range(4)])
 Cross=Cm[:,neg];El,Yl=S['allEh'](p0,p0-P,M)
 Ec=(Cross@El.reshape(N,-1)).reshape(N,N,4);Yc=(Cross@Yl.reshape(N,-1)).reshape(N,4,4)
 # first-first sorted AB contraction in implicit solve
 V=np.zeros((N,4),complex);RR=np.zeros_like(AF@Eh)
 ks=(P+2*np.pi*al)/L;ls=(-P+2*np.pi*al)/L
 for m,kv in enumerate(ks):
  pm=np.array([rid(l+al[m])for l in al]);po=proj[pm]
  wo,Po=eig(qi+kv);wi,Pi0=eig(qi)
  for mu in range(4):
   dh0=dh(qi,kv,mu);dp=(po@dh0@(I-proji)+(I-po)@dh0@proji)/(wo+wi)[:,None,None]
   vv=np.zeros((R,4,4),complex);vv[pm]=dp@Ec[4*m+mu].reshape(R,4,4);V+=vv.reshape(N,4)
   ds=np.concatenate([x*I for x in S['pathco'](qi,kv,mu)],axis=1);dsrev=np.concatenate([x*I for x in S['pathco'](q,-kv,mu)],axis=1)
   dAF=np.vstack([np.zeros((len(S['plus']),N)),ds[2:,:]])
   dAG=np.vstack([(-dsrev.conj().T)[S['plus'],:],np.zeros((2,4))])
   RR+=dAG@Yc[4*m+mu]-dAF@Ec[4*m+mu]
 # direct second path P2 and S2 contraction
 Ssum=np.zeros(R,complex)
 for mu,nu in it.product(range(4),repeat=2):Ssum+=S2contract(q,ks,ls,Cross[mu::4,nu::4],mu,nu)
 V+=P2V_res(p0,P,Cm,Eh,32)
 SS2=np.concatenate([z*I for z in Ssum],axis=1)
 AF2=np.vstack([np.zeros((len(S['plus']),N)),SS2[2:,:]])
 AG2=np.vstack([SS2.conj().T[S['plus'],:],np.zeros((2,4))])
 RR+=AG2@H-AF2@Eh
 out=(np.eye(N)-Mgr)@V+K@RR
 return out

from numpy.polynomial.legendre import leggauss
def P2V_res(p0,P,Cm,Eh,nquad):
 # unitary site spin transform and gauge midpoint transform.
 q=(p0+2*np.pi*al)/L;qm=(p0-P+2*np.pi*al)/L;qg=(P+2*np.pi*al)/L
 D0=np.kron(L**-2*np.exp(1j*al@q.T),np.eye(4));Dm=np.kron(L**-2*np.exp(1j*al@qm.T),np.eye(4));Dg=np.kron(L**-2*np.exp(1j*al@qg.T),np.eye(4))*np.exp(1j*qg.reshape(-1)/2)[None,:]
 Cz=L**4*(Dg@Cm@Dg.conj().T)
 e0=np.repeat(np.arange(R),4);e1=[];cross=[];mus=np.tile(np.arange(4),R)
 for r in al:
  for mu in range(4):
   z=r.copy();z[mu]+=1;h=int(z[mu]>L//2)
   if h:z[mu]-=L
   e1.append(rid(z));cross.append(h)
 e1=np.array(e1);cross=np.array(cross)
 def edgeblocks(pin,pout):
  fw=-.5*Gamma@(I-Gm[mus]);bw=.5*Gamma@(I+Gm[mus])
  fw*=np.exp(1j*pin[mus]*cross)[:,None,None];bw*=np.exp(-1j*pout[mus]*cross)[:,None,None]
  return [(e0,e1,fw),(e1,e0,bw)]
 left=edgeblocks(p0-P,p0);right=edgeblocks(p0,p0-P)
 # mixed direct seagull AB half same-link second link exp.
 fw=-.25*Gamma@(I-Gm[mus]);bw=-.25*Gamma@(I+Gm[mus])
 fw*=np.exp(1j*p0[mus]*cross)[:,None,None];bw*=np.exp(-1j*p0[mus]*cross)[:,None,None]
 seag=np.zeros((R,R,4,4),complex);diag=Cz.diagonal()
 np.add.at(seag,(e0,e1),fw*diag[:,None,None]);np.add.at(seag,(e1,e0),bw*diag[:,None,None])
 seag=seag.transpose(0,2,1,3).reshape(N,N)
 out=np.zeros_like(Eh);hf=H0(q);hm=H0(qm)
 # integrand both ±it. Gauss-Legendre on t=tan(pi x/2), x in (0,1).
 xs,ws=leggauss(nquad);us=(xs+1)*np.pi/4
 for u,w in zip(us,ws):
  t=np.tan(u);weight=w/8/np.cos(u)**2 # (1/(2pi)) * du=(π/4) ->1/8
  for sg in (1,-1):
   Rf=np.linalg.inv(hf-1j*sg*t*I);Rm=np.linalg.inv(hm-1j*sg*t*I)
   vr=(D0@(Rf@Eh.reshape(R,4,4)).reshape(N,4)).reshape(R,4,4)
   Rmc=(Dm@block_diag(*Rm)@Dm.conj().T).reshape(R,4,R,4).transpose(0,2,1,3)
   z=-(seag@vr.reshape(N,4)).reshape(R,4,4)
   for rows,cols,Lb in left:
    for row2,col2,Rb in right:
     vv=Rb@vr[col2]
     blocks=Rmc[cols[:,None],row2[None,:]]
     prod=np.einsum('efab,fbc,ef->eac',blocks,vv,Cz,optimize=True)
     np.add.at(z,rows,Lb@prod)
   out+=weight*(Rf@(D0.conj().T@z.reshape(N,4)).reshape(R,4,4)).reshape(N,4)
 return out


from scipy.linalg import block_diag
from functools import lru_cache
from numpy.polynomial.legendre import leggauss
def ext_derivative(p_in,p_out,p,b,Atr,M):
 a=S['flat'](tuple(p_in),M);b0=S['flat'](tuple(p_out),M)
 q,proj,PP,H,SS,AF,AG,K,T,Mgr,Eh,Ep=a
 qo,projo,Po,Ho,So,AFo,AGo,Ko,To,Mo,Eho,Epo=b0
 dP=np.zeros_like(PP);dS=np.zeros_like(SS);dSd=np.zeros_like(SS.T)
 for m,kv in enumerate((p+2*np.pi*al)/L):
  ix=np.array([rid(l+al[m])for l in al]);po=projo[ix];wo,_=eig(q+kv);wi,_=eig(q)
  for mu in range(4):
   amp=Atr[m,mu]
   if abs(amp)<1e-16:continue
   d=dh(q,kv,mu);dp=(po@d@(I-proj)+(I-po)@d@proj)/(wo+wi)[:,None,None]
   dr=dP.reshape(R,4,R,4);dr[ix,:,np.arange(R),:]+=amp*dp
   ds=np.concatenate([x*I for x in S['pathco'](q,kv,mu)],axis=1);dsrev=np.concatenate([x*I for x in S['pathco'](qo,-kv,mu)],axis=1)
   dS+=amp*ds;dSd-=amp*dsrev.conj().T
 dAF=np.vstack([np.zeros((len(S['plus']),N)),dS[2:,:]])
 dAG=np.vstack([dSd[S['plus'],:],np.zeros((2,4))])
 dH=np.zeros((4,4),complex)
 for mu in range(4):
  if abs(b[mu])<1e-16:continue
  vv=S['covP'](p_in[None,:],p,mu,M*L)[0];dH+=b[mu]*(Ho@vv@(I-H)+(I-Ho)@vv@H)
 return dP,dAF,dAG,dH
# generic physical site transform of an alias wave, spin or gauge.
def Ds(q,mid=False):
 D=np.kron(L**-2*np.exp(1j*al@q.T),I)
 return D*np.exp(1j*q.reshape(-1)/2)[None,:] if mid else D
e0=np.repeat(np.arange(R),4);e1=[];cross=[];mus=np.tile(np.arange(4),R)
for r in al:
 for mu in range(4):
  z=r.copy();z[mu]+=1;h=int(z[mu]>L//2)
  if h:z[mu]-=L
  e1.append(rid(z));cross.append(h)
e1=np.array(e1);cross=np.array(cross)
def edgeblocks(pin,pout,second=False):
 fw=(-.25 if second else -.5)*Gamma@(I-Gm[mus]);bw=(-.25 if second else .5)*Gamma@(I+Gm[mus])
 fw*=np.exp(1j*pin[mus]*cross)[:,None,None];bw*=np.exp(-1j*pout[mus]*cross)[:,None,None]
 return [(e0,e1,fw),(e1,e0,bw)]
def localMixedP2read(pin,P,p,Atr,W,Eh,nquad=24):
 # internal wave -P first (right), ext p last (left). Output -P, mid=-p-P.
 pmid=pin-P;pout=pmid+p
 qi=(pin+2*np.pi*al)/L;qm=(pmid+2*np.pi*al)/L;qo=(pout+2*np.pi*al)/L;qg=(-P+2*np.pi*al)/L;qe=(p+2*np.pi*al)/L
 Di=Ds(qi);Dm=Ds(qm);Do=Ds(qo)
 phase=L**2*Ds(qg,True) # unit site wave map internal aliases→residue links
 # W linked covariance-source rows per internal alias j, transform to residue spin columns, then sum j wave.
 Wres=(phase@(W@Do.conj().T).reshape(N,-1)).reshape(N,2,N)
 ext=L**2*Ds(qe,True)@Atr.reshape(N)
 # ext derivative local operator spin row/col cell
 Dext=np.zeros((R,R,4,4),complex)
 for rr,cc,V in edgeblocks(pmid,pout):np.add.at(Dext,(rr,cc),V*ext[:,None,None])
 Dext=Dext.transpose(0,2,1,3).reshape(N,N)
 inner=edgeblocks(pin,pmid);seag=edgeblocks(pin,pout,True)
 hfi=H0(qi);hfm=H0(qm);hfo=H0(qo);out=np.zeros((2,4),complex)
 xs,ws=leggauss(nquad)
 for u,w in zip((xs+1)*np.pi/4,ws):
  t=np.tan(u);weight=w/8/np.cos(u)**2
  for sg in (1,-1):
   Ri=np.linalg.inv(hfi-1j*sg*t*I);Rm=np.linalg.inv(hfm-1j*sg*t*I);Ro=np.linalg.inv(hfo-1j*sg*t*I)
   v=(Di@(Ri@Eh.reshape(R,4,4)).reshape(N,4)).reshape(R,4,4)
   # Wres R_out and Wres R_out Dext R_mid using alias transforms.
   w0=(np.einsum('xri,rij->xrj',(Wres.reshape(N*2,N)@Do).reshape(N*2,R,4),Ro)).reshape(N*2,N)@Do.conj().T
   w1=(np.einsum('xri,rij->xrj',(w0@Dext@Dm).reshape(N*2,R,4),Rm)).reshape(N*2,N)@Dm.conj().T
   w0=w0.reshape(N,2,R,4);w1=w1.reshape(N,2,R,4)
   z=0
   for rr,cc,V in inner:z=z+np.sum(w1[np.arange(N),:,rr,:]@V@v[cc],axis=0)
   for rr,cc,V in seag:z=z-np.sum((w0[np.arange(N),:,rr,:]@V@v[cc])*ext[:,None,None],axis=0)
   out+=weight*z
 return out
# exact mixed S row path query as linear in internal gauge link, ext all aliases.
def S2mix_path(pin,P,p,Atr,internal_first=False):
 # internal wave momentum -P; external p; output coarse pin+p-P.
 qi=(pin+2*np.pi*al)/L;qg=(-P+2*np.pi*al)/L;qe=(p+2*np.pi*al)/L
 ext=L**2*Ds(qe,True)@Atr.reshape(N);phase=L**2*Ds(qg,True)
 w=np.array([1.])
 for _ in range(4):w=np.convolve(w,np.ones(L)/L)
 n=len(w)//2;coords=np.array(list(it.product(range(-n,n+1),repeat=4)));T=np.zeros((len(coords),N),complex)
 @lru_cache(None)
 def seg(x,mu,d):
  z=np.array(x);ids=[];ph=[];ev=[]
  h=int(np.sign(d))
  for _ in range(abs(d)):
   base=z.copy()
   if h<0:base[mu]-=1
   r=(base+L//2)%L-L//2;y=(base-r)//L;ie=4*rid(r)+mu
   ids.append(ie);ph.append(h*np.exp(-1j*P@y));ev.append(h*np.exp(1j*p@y)*ext[ie]);z[mu]+=h
  return ids,ph,ev
 for i,x in enumerate(coords):
  if not np.any(x):continue
  wt=np.prod(w[x+n])/24
  for perm in it.permutations(range(4)):
   cur=np.zeros(4,int);ids=[];ph=[];ev=[]
   for mu in perm:
    a,b,c=seg(tuple(cur),mu,x[mu]);ids+=a;ph+=b;ev+=c;cur[mu]=x[mu]
   ev=np.array(ev);prev=np.cumsum(ev)-.5*ev
   if internal_first:prev=np.sum(ev)-prev
   np.add.at(T[i],ids,wt*np.array(ph)*prev)
 return L**(-.5)*((np.exp(1j*qi@coords.T)@T)@phase).T # gauge j, fine alias i
def F1internalE2(P,p,b,M=1,nquad=24):
 qa,_,_,Cm,_,_=G['rootMean'](P,M);qe,_,Atr,_,_,_=G['rootMean'](p,M);ae=Atr@b
 pin=-p;pmid=-p-P;pout=-P
 ai=S['flat'](tuple(pin),M);ao=S['flat'](tuple(pout),M)
 Eh=ai[-2];H=ai[3];embed=H[:,2:]@np.linalg.inv(H[2:,2:]);Mo=ao[-3];Ko=ao[7];Eho=ao[-2]
 # source gauge color a at P, output spin row at -P. W_j covariance to internal mode -P.
 Wraw=np.zeros((N,2,N),complex)
 for i in range(R):
  sl=rid(-al[i])
  for mu in range(4):
   row=Cspin@np.einsum('f,fab->ab',S['clov'](qa[i],np.eye(4)[mu]),GG)
   Wraw[4*i+mu,:,4*sl+2:4*sl+4]=row
 neg=np.array([4*rid(-l)+mu for l in al for mu in range(4)])
 W=(Cm[:,neg].T@Wraw.reshape(N,-1)).reshape(N,2,N)
 WV=W@(np.eye(N)-Mo);WK=W@Ko
 E1,Y1=S['allEh'](pin,pmid,M)
 dP,dAF,dAG,dH=ext_derivative(pmid,pout,p,b,ae,M)
 # ordered external-left first-first, moving H correction.
 first=np.sum(WV@(dP@E1)+WK@(dAG@Y1-dAF@E1)-W@(Eho@dH@Y1),axis=0)
 t=time.perf_counter();directP=localMixedP2read(pin,P,p,ae,WV,Eh,nquad);print('mixed direct P2 contracted',np.linalg.norm(directP),'time',time.perf_counter()-t,flush=True)
 # direct S2 and reversed path for AG†: swap order, reverse waves and ext amplitude; reindex internal j
 t=time.perf_counter();Sf=S2mix_path(pin,P,p,ae,False);Sr=S2mix_path(pout,-P,-p,ae[neg.reshape(R,4)[:,0]//4].conj(),True)
 # ext reverse aliases = -l, physical midpoint amplitude conjugate under reversal.
 Sd=Sr[neg].conj()
 # AF2 lower S2 E0, AG2 upper Sdag H
 Eminus=Eh.reshape(R,4,4)[:,2:,:]
 af=np.einsum('ji,iab->jab',Sf,Eminus) # j,2,4
 af=np.concatenate([np.zeros((N,len(S['plus']),4)),af],axis=1)
 ag=np.einsum('ji,ab->jiab',Sd,H[:2,:]).reshape(N,2*R,4)
 ag=np.concatenate([ag,np.zeros((N,2,4))],axis=1)
 directS=np.sum(WK@(ag-af),axis=0)
 print('mixed direct S2 contracted',np.linalg.norm(directS),'time',time.perf_counter()-t,flush=True)
 # native color +8 ordered ext/internal; integrated normalization L^-2, surviving spin frame.
 return 8*L**-2*(first+directP+directS)@embed

def Mlim(q,M,D=None):
 P=S['band'](q[None,:],M)[0];X=P[2:,:2]@np.linalg.inv(P[:2,:2]);Gm=np.vstack([np.eye(2),X]);Pplus=np.hstack([np.eye(2),np.zeros((2,2))]);out=Gm@Pplus
 if D is not None:
  H=S['band']((D*q)[None,:],M*D)[0];ss=D**(-.5)*np.prod(S['w'](q,D,S['j']));out+=ss**2*Gm@H[:2,2:]@np.hstack([-X,np.eye(2)])
 return out
def W1J1(P,p,b,M=1,D=None):
 qsrc=-p-P
 qa,_,_,Cm,_,_=G['rootMean'](P,M);qe,_,Ae,_,_,_=G['rootMean'](p,M);ae=Ae@b
 a=S['flat'](tuple(qsrc),M);H=a[3];Eh=a[-2]
 # source F1 external, spin input at -p, internal gauge +P.
 Eint,_=S['allEh'](qsrc,-p,M)
 Jext=np.zeros((N,2,4),complex)
 for l in range(R):
  row=Cspin@np.einsum('f,fab->ab',S['clov'](qe[l],ae[l]),GG)
  j=rid(-al[l]);Jext+=row@Eint[:,4*j+2:4*j+4,:]
 # source F1 internal, spin input at -P, external derivative with full root mean and moving coarse H.
 ao=S['flat'](tuple(-P),M);Ko=ao[7];Mo=ao[-3];AGo=ao[6]
 dP,dAF,dAG,dH=ext_derivative(qsrc,-P,p,b,ae,M)
 Eext=(np.eye(N)-Mo)@dP@Eh+Ko@(dAG@H+AGo@dH-dAF@Eh)
 Jint=np.zeros((R,4,2,4),complex)
 for l in range(R):
  for mu in range(4):
   row=Cspin@np.einsum('f,fab->ab',S['clov'](qa[l],np.eye(4)[mu]),GG);j=rid(-al[l]);Jint[l,mu]=row@Eext[4*j+2:4*j+4,:]
 # source raw clover F2 ext color3 × internal a.
 J2=np.zeros_like(Jint);idx3=np.array([[rid(-l-m)for m in al]for l in al]);sp=Eh.reshape(R,4,4)[idx3,2:,:]
 for mu in range(4):
  FF=0
  for nu in range(4):FF+=np.array([np.broadcast_to(clover2(qe[None,:,:],qa[:,None,:],nu,mu,i,j),(R,R))for i,j in planes])*ae[None,:,nu][None,:,:]
  row=np.einsum('fij,fab->ijab',FF,Cspin[None]@GG);J2[:,mu]=np.sum(row@sp,axis=1)
 # W1 internal graph at momentum -P, creator at qsrc, hole at -p.
 _,YY=S['allEh'](-p,qsrc,M);Hf=S['flat'](tuple(-p),M)[3];embed=Hf[:,2:]@np.linalg.inv(Hf[2:,2:])
 F=(I-Mlim(qsrc,M*L,D))@YY@embed
 neg=np.array([4*rid(-l)+mu for l in al for mu in range(4)])
 Fp=(Cm@F[neg].reshape(N,-1)).reshape(N,4,2)
 # raw source color factors × W graph -8,+8,+4.
 a1=-8*L**-2*np.sum(Jext@Fp,axis=0)
 a2=8*L**-2*np.sum(Jint.reshape(N,2,4)@Fp,axis=0)
 a3=4*L**-2*np.sum(J2.reshape(N,2,4)@Fp,axis=0)
 return a1,a2,a3
P=np.array([.51,.39,.33,.21]);p=np.array([.02,.03,.04,.03]);b=np.array([.3,-.2,.4,-.1]);ref=Cspin@np.einsum('f,fab->ab',S['clov'](p,b),GG)
for D in (3,None):
 t=time.perf_counter();xs=np.array(W1J1(P,p,b,1,D));ys=np.array(W1J1(-P,p,b,1,D));zz=(xs+ys)/2
 for name,X in [('P',xs),('-P',ys),('sym',zz)]:
  print('W1J1 D',D,name,[np.vdot(ref,z)/np.vdot(ref,ref)for z in X], 'sum',np.vdot(ref,np.sum(X,axis=0))/np.vdot(ref,ref),flush=True)
 print('time',time.perf_counter()-t,flush=True)

```
Author-lane exact finite or algebraic supplier; complete soft/stationary integrated source and independent assessment still separate. No D01.2 grade change.
