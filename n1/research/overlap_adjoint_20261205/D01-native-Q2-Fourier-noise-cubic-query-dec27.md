# Fast nonlinear predictor Q2 and complete noise-bond cubic tensor query
Signed Dot D01 numerical lane, Dec27. Source pins November §§7.1,8.7,9.2–3 and Eq9.22 exactly as in the earlier native stationary frame quaternion line sweep; actual full ordered pair minimizing gauge frame and weighted recenter; no actual inherited gauge base or full conditional mean supplied. J6 L3 n55 prescribed local geometry finite test; L3 below unverified sufficient large-L threshold.

For two fine plane waves color1/2, represent coefficient functions of pair x,z as sum of monomial times exp(i k·x_mask+i k·z_mask+i l·x_mask'+i l·z_mask'). At weak degree2 each wave occurs once; masks disjoint, only polynomial powers from removable vanishing directional momentum. First path u_A from signed midpoint D(n,k) finite difference with prefix phase. Mixed second path vector color3 r=BA−AB, obtained from ordered I above, not product of coordinate-order means. Average over all 24 orders. First frame logarithms a=−E_z u_A, b=−E_z u_B; mixed frame log vector c=−E_z(r+u_A b(z)−u_B a(z)), as derived in npcoef note. The input full pair frame equation is left-stationary; both uniform and weighted frame averages evaluate by product of one-dimensional Fourier moments. Weighted recenter ζ_A=−E_w a, ζ_B=−E_w b, ζ_AB=−E_w c; mixed centered log c'=c+ζ_AB−ζ_A b+ζ_B a. At bond direction rho second patch translates by L, so wave multipliers p_a=e^{iLk_rho},p_b analog. Connector A/B first order x,y and mixed r_c computed exact signed path. Centered predicted vector mixed = (1−p_a p_b)c'+r_c−a' y+b' x+(a'+x)p_b b'−(b'+y)p_a a', averaged with w. First vectors similarly (1−p_a)a'+x etc. This follows from quaternion vector product −cross and unit-mean normalization; scalar correction enters vector only at degree3. Rooted conversion applies h_root^-1 on left and translated h_root on right, same ordered formula. All operations finite sparse dictionaries with ≤few hundred keys and 1d moments, no n⁴ arrays. Exact zero cases use D(n,0)=n=z−x polynomial, I(n;0,l)=D_l'(n,l)/i, I(n;l,0)=nD−I(n;0,l), I(n;0,0)=n²/2. For total k+l an integer multiple of 2π use (-1)^m n. For input waves fold components to principal zone and restore midpoint link phase (-1)^m on their amplitude when needed.

Direct replay eight generic mixed same/distinct-axis centered/rooted cosine fixtures against full 4D quaternion sweeps n3: max error 1.85e−18. Ten zero-frequency checks (same axis one/both zero, exact opposite directional frequencies, distinct both zero) max2.23e−18. Actual J6 full n55 spectator fixture analytic value −.0010184837453052595, exact Fourier polynomial zero-frequency result centered −.0010184837453052601 and rooted −.0010184837453052604, direct full n55 spectator sweep −.0010184837453052588. Exact zero directions now included without limiting finite differences.

## Complete centered noise cubic query on root bond
Let q_a,q_b denote exact first predictor vector and q_ab mixed vector given by this code for two input fine waves. Coarse frame site directions C_a,C_b translate with p_a,p_b. Compensated Q = e^C Qhat e^{-C'} has z_a=q_a+(1−p_a)C_a and z_ab=q_ab−C_a q_b+C_b q_a+(C_a+q_a)p_b C_b−(C_b+q_b)p_a C_a for color1/2. For three direction labels a,b,c (colors1,2,3), coarse bond B values already include their midpoint phases. Noise cubic κs(e^B[e^C Qhat e^{-C'}]⁻¹) coefficient abc is

−κ[(B_a−z_a) z_bc −(B_b−z_b) z_ac +(B_c−z_c) z_ab].

BCH commutator drops against the linear mismatch exactly by orthogonality; sign of middle term follows e1×e3=−e2. This tensor query gives every finite root bond contribution including coarse frame directions. Sum over rho and compatible coarse Fourier momenta; external coarse B midpoint phase must be restored in caller and root density Fourier volume normalized. Distinct color slots suffice by equivariant f_{abc}. Replayed previous nonzero profile with pure external coarse B=color3: exact complex Fourier mode sum +.00101848374530526 in noise action (opposite predictor sign), imaginary roundoff 1.08e−19.

For actual stationary a2, use f_B from full S3 at A_lin, derivative wrt fine slice and frame, solve −C_id f_B in same quotient. This code supplies all nonlinear noise-bond P3 queries, not transported gauge base Wilson/r3 rows or graph scalar determinants. Need actual fixed-L alias contractions A_lin and quotient C (available blockcov reference), whole P3 from inherited curvature weights (still missing literal evaluation), plus source lift. Scope not full coefficient.

Runnable implementation:
```python
import numpy as np,itertools as it
from collections import defaultdict
from math import pi
L=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2
w=np.array([1.])
for _ in range(J):w=np.convolve(w,np.ones(L)/L)
w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.
def add(*args):
 out=defaultdict(complex)
 for D,c in args:
  for key,v in D.items():out[key]+=c*v
 return dict(out)
def mul(A,B):
 out=defaultdict(complex)
 for a,u in A.items():
  for b,v in B.items():
   assert not any(x&y for x,y in zip(a[:4],b[:4]))
   out[tuple(x|y for x,y in zip(a[:4],b[:4]))+tuple(x+y for x,y in zip(a[4:],b[4:]))]+=u*v
 return dict(out)

ZERO=(0,)*8
def diffpow(A,mu):
 out=defaultdict(complex)
 for key,v in A.items():
  a=list(key);a[8+mu]+=1;out[tuple(a)]+=v
  b=list(key);b[4+mu]+=1;out[tuple(b)]-=v
 return dict(out)
def first_path(k,mu,order,which):
 before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;b=before
 def key(mask):return ((ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask))+ZERO
 if abs(k[mu])<1e-13:return diffpow({key(b):1},mu)
 c=1/(2j*np.sin(k[mu]/2))
 return {key(b|s):c,key(b):-c}
def second_path(k,l,mu,nu,order):
 u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)
 if mu!=nu:return mul(u,v) if order.index(nu)<order.index(mu) else add((mul(u,v),-1))
 b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu
 def key(a,c):return (ALL^a,a,ALL^c,c)+ZERO
 ka,la=k[mu],l[mu]
 def dd(x,ak,al):
  if abs(np.expm1(1j*x))<1e-13:return diffpow({key(b,b):int(round(np.cos(x/2)))},mu)
  return {key(b|s if ak else b,b|s if al else b):1/(2j*np.sin(x/2)),key(b,b):-1/(2j*np.sin(x/2))}
 if abs(ka)<1e-13 and abs(la)<1e-13:return {}
 if abs(ka)<1e-13 or abs(la)<1e-13:
  h=la if abs(ka)<1e-13 else ka
  ak=abs(la)<1e-13;al=not ak
  D=dd(h,ak,al)
  d=(1/(2j*np.sin(h/2)));dp=-.5/np.tan(h/2)*d
  shifted={key(b|s if ak else b,b|s if al else b):d}
  # D'(n,h)/i (derivative fixed n)
  I0=add((diffpow(shifted,mu),1),(D,-.5/(1j*np.tan(h/2))))
  r=add((diffpow(D,mu),1),(I0,-2))
  return r if abs(ka)<1e-13 else add((r,-1))
 dk=dd(ka,True,False);dl=dd(la,False,True);dkl=dd(ka+la,True,True)
 ab=add((dkl,1/np.expm1(1j*ka)+.5),(dl,-np.exp(1j*ka/2)/np.expm1(1j*ka)))
 ba=add((dkl,1/np.expm1(1j*la)+.5),(dk,-np.exp(1j*la/2)/np.expm1(1j*la)))
 return add((ba,1),(ab,-1))
def meanZ(A,k,l,w):
 out=defaultdict(complex)
 for key,v in A.items():
  ax,az,bx,bz=key[:4];wt=1
  for i in range(4):wt*=sum(w*grid**key[8+i]*np.exp(1j*grid*(k[i]*((az>>i)&1)+l[i]*((bz>>i)&1))))
  out[(ax,0,bx,0)+key[4:8]+(0,)*4]+=v*wt
 return dict(out)
def meanX(A,k,l,w):
 out=0j
 for key,v in A.items():
  ax,az,bx,bz=key[:4];assert az==bz==0 and not any(key[8:]);wt=1
  for i in range(4):wt*=sum(w*grid**key[4+i]*np.exp(1j*grid*(k[i]*((ax>>i)&1)+l[i]*((bx>>i)&1))))
  out+=v*wt
 return out
def moveXZ(A):return {(0,key[0],0,key[2])+(0,)*4+key[4:8]:v for key,v in A.items()}
def origin(A):return sum(v for key,v in A.items()if not any(key[4:]))
def q2(k,l,mu,nu,rho,rooted=False):
 def fm(k,mu,which):
  A=add(*[(first_path(k,mu,o,which),1/24)for o in perms]);return add((meanZ(A,k0,l0,np.ones(n)/n),-1)),A
 global k0,l0;k0,l0=k,l
 a,u=fm(k,mu,0);b,v=fm(l,nu,1)
 r=add(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])
 br=add((meanZ(add((r,1),(mul(u,moveXZ(b)),1),(mul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))
 za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)
 Z={(0,0,0,0)+ZERO:1}
 ac=add((a,1),(Z,za));bc=add((b,1),(Z,zb));brc=add((br,1),(Z,zab),(b,-za),(a,zb))
 pa=np.exp(1j*k[rho]*L);pb=np.exp(1j*l[rho]*L)
 def D(k):return L*int(round(np.cos(k/2))) if abs(np.expm1(1j*k))<1e-13 else np.expm1(1j*k*L)/(2j*np.sin(k/2))
 x={(ALL,0,0,0)+ZERO:D(k[rho])}if mu==rho else {}
 y={(0,0,ALL,0)+ZERO:D(l[rho])}if nu==rho else {}
 if mu==nu==rho:
  ka=k[rho];la=l[rho];d=D(ka+la)
  if abs(ka)<1e-13 and abs(la)<1e-13:vrc=0
  elif abs(ka)<1e-13 or abs(la)<1e-13:
   h=la if abs(ka)<1e-13 else ka
   I0=sum((s+.5)*np.exp(1j*h*(s+.5))for s in range(L));vrc=L*D(h)-2*I0
   if abs(la)<1e-13:vrc=-vrc
  else:vrc=(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)
  rc={(ALL,0,ALL,0)+ZERO:vrc}
 else:rc={}
 AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))
 Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))
 qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)
 if rooted:
  ar=origin(ac);br1=origin(bc);br2=origin(brc)
  # (-h) Q (h' translated), including vector cross products
  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)
 return q2,qa,qb


# color tensor query along coarse bond rho, for two single-component fine waves + optional coarse frame amplitudes.
# All frame and B amplitudes are at coarse-root origin; pure B is midpoint coarse bond value.
def pairZ(k,l,mu,nu,rho,Ca,Cb,aa=1,ab=1,rooted=False):
 q,qa,qb=q2(k,l,mu,nu,rho,rooted)
 q*=aa*ab;qa*=aa;qb*=ab
 pa=np.exp(1j*k[rho]*L);pb=np.exp(1j*l[rho]*L)
 z1a=qa+(1-pa)*Ca;z1b=qb+(1-pb)*Cb
 z2=q-Ca*qb+Cb*qa+(Ca+qa)*pb*Cb-(Cb+qb)*pa*Ca
 return z1a,z1b,z2
# one complete noise cubic coefficient query for color1,2,3, with X_a=(k,mu,amp,C,B_rho).
def noiseCubic(X,Y,Z,rho,kappa=1):
 def pair(A,B):
  k,mu,aa,C,B1=A;l,nu,ab,D,B2=B
  za,zb,z=pairZ(k,l,mu,nu,rho,C,D,aa,ab)
  return za,zb,z
 za,zb,zab=pair(X,Y);_,zc,zac=pair(X,Z);_,_,zbc=pair(Y,Z)
 return -kappa*((X[4]-za)*zbc-(Y[4]-zb)*zac+(Z[4]-zc)*zab)
# Query exact previous u,v plus pure external coarse B color3, at arbitrary rooted location.
k=np.array([2*pi*5/126,0,0,0]);l=np.array([0,2*pi*6/126,0,0]);z=0j
for a,b in it.product((1,-1),repeat=2):
 # pure external B direction has no fine amplitude/frame, arbitrary matching momentum for scalar.
 zz=noiseCubic((a*k,2,.03,0,0),(b*l,0,.04,0,0),(-a*k-b*l,2,0,0,1),2)
 z+=zz*np.exp(1j*(a*.35+b*.21))/4
print('exact noise cubic query',z,flush=True)
assert abs(z-.0010184837453052595)<1e-13

```

Independent direct zero-frequency frame replay (generic check similarly from previous checkpoint):
```python
import numpy as np,itertools as it,math
D=4
def one(shape):
    q=np.zeros(shape+(D+1,4));q[...,0,0]=1;return q
def rawmul(a,b):
    s=a[...,0]*b[...,0]-np.sum(a[...,1:]*b[...,1:],axis=-1)
    v=a[...,:1]*b[...,1:]+b[...,:1]*a[...,1:]-np.cross(a[...,1:],b[...,1:])
    return np.concatenate((s[...,None],v),-1)
def mul(a,b):
    c=np.zeros(np.broadcast_shapes(a.shape[:-2],b.shape[:-2])+(D+1,4))
    for k in range(D+1):
        for j in range(k+1):c[...,k,:]+=rawmul(a[...,j,:],b[...,k-j,:])
    return c
def inv(q):
    r=q.copy();r[...,1:]*=-1;return r
def exp(a):
    r=one(a.shape[:-2]);p=r.copy()
    for k in range(1,D+1):p=mul(p,a)/k;r+=p
    return r
def log(q):
    u=one(q.shape[:-2]);v=q-u;p=u.copy();r=np.zeros_like(q)
    for k in range(1,D+1):p=mul(p,v);r+=(-1)**(k-1)*p/k
    return r
def prefixes(U):
    out=[]
    for mu in range(U.shape[0]):
        A=np.moveaxis(U[mu],mu,0);P=one(A.shape[:-2])
        for x in range(1,A.shape[0]):P[x]=mul(P[x-1],A[x-1])
        out.append(np.moveaxis(P,0,mu))
    return out
def line(P,f,mu): return mul(inv(P),np.sum(mul(P,f),axis=mu,keepdims=True))
def ave_path(pref,f):
    d=len(pref);a={0:f}
    for k in range(1,d+1):
        b={}
        for S in it.combinations(range(d),k):
            mask=sum(1<<j for j in S)
            b[mask]=sum((line(pref[j],a[mask^(1<<j)],j) for j in S),np.zeros_like(f))
        a=b
    return a[(1<<d)-1]/(math.factorial(d)*np.prod(f.shape[:-2]))
def frame(U,w):
    pref=prefixes(U);sh=U.shape[1:-2];a=np.zeros(sh+(D+1,4));axes=tuple(range(len(sh)))
    for k in range(1,D+1):
        h=exp(a);F=mul(h,ave_path(pref,inv(h)))[...,k,1:]
        a[...,k,1:]=-F+np.mean(F,axis=axes,keepdims=True)
    h=exp(a);res=np.max(abs(mul(h,ave_path(pref,inv(h)))[...,1:,1:]))
    z=np.zeros((D+1,4))
    for k in range(1,D+1):
        z[k,1:]=-np.sum(w[...,None]*log(mul(exp(z),h))[...,k,1:],axis=axes)
    h=mul(exp(z),h);cres=np.max(abs(np.sum(w[...,None,None]*log(h),axis=axes)))
    return h,res,cres
def unitmean(m):
    p=mul(m,inv(m));assert max(abs(p[:,1:]).ravel())<1e-12
    b=p-one(());r=one(());a=one(())
    for k in range(1,D+1):a=mul(a,b)*(-.5-k+1)/k;r+=a
    return mul(m,r)
def bond(U,L,n,w):
    h0,a,b=frame(U[:,:n],w);h1,c,d=frame(U[:,L:],w)
    p=one((n,)*4)
    for j in range(L):p=mul(p,U[0,j:j+n])
    X=mul(mul(h0,p),inv(h1));m=np.sum(w[...,None,None]*X,axis=(0,1,2,3));Q=unitmean(m)
    residuals=(a,b,c,d,np.max(abs(mul(m,inv(Q))[:,1:])),np.max(abs(mul(Q,inv(Q))-one(()))))
    center=(n//2,)*4
    rooted=mul(mul(inv(h0[center]),Q),h1[center])
    return Q,rooted,residuals
def brute(U,f):
    d=U.shape[0];n=U.shape[1];out=np.zeros_like(f);sites=list(it.product(range(n),repeat=d))
    for x in sites:
        for z in sites:
            for perm in it.permutations(range(d)):
                y=list(x);p=one(())
                for mu in perm:
                    while y[mu]<z[mu]:
                        p=mul(p,U[(mu,*y)]);y[mu]+=1
                    while y[mu]>z[mu]:
                        y[mu]-=1;p=mul(p,inv(U[(mu,*y)]))
                out[x]+=mul(p,f[z])/(len(sites)*math.factorial(d))
    return out

import numpy as np,itertools as it
from collections import defaultdict
from math import pi
L=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2
w=np.array([1.])
for _ in range(J):w=np.convolve(w,np.ones(L)/L)
w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.
def padd(*args):
 out=defaultdict(complex)
 for D,c in args:
  for key,v in D.items():out[key]+=c*v
 return dict(out)
def pmul(A,B):
 out=defaultdict(complex)
 for a,u in A.items():
  for b,v in B.items():
   assert not any(x&y for x,y in zip(a[:4],b[:4]))
   out[tuple(x|y for x,y in zip(a[:4],b[:4]))+tuple(x+y for x,y in zip(a[4:],b[4:]))]+=u*v
 return dict(out)

ZERO=(0,)*8
def diffpow(A,mu):
 out=defaultdict(complex)
 for key,v in A.items():
  a=list(key);a[8+mu]+=1;out[tuple(a)]+=v
  b=list(key);b[4+mu]+=1;out[tuple(b)]-=v
 return dict(out)
def first_path(k,mu,order,which):
 before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;b=before
 def key(mask):return ((ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask))+ZERO
 if abs(k[mu])<1e-13:return diffpow({key(b):1},mu)
 c=1/(2j*np.sin(k[mu]/2))
 return {key(b|s):c,key(b):-c}
def second_path(k,l,mu,nu,order):
 u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)
 if mu!=nu:return pmul(u,v) if order.index(nu)<order.index(mu) else padd((pmul(u,v),-1))
 b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu
 def key(a,c):return (ALL^a,a,ALL^c,c)+ZERO
 ka,la=k[mu],l[mu]
 def dd(x,ak,al):
  if abs(x)<1e-13:return diffpow({key(b,b):1},mu)
  return {key(b|s if ak else b,b|s if al else b):1/(2j*np.sin(x/2)),key(b,b):-1/(2j*np.sin(x/2))}
 if abs(ka)<1e-13 and abs(la)<1e-13:return {}
 if abs(ka)<1e-13 or abs(la)<1e-13:
  h=la if abs(ka)<1e-13 else ka
  ak=abs(la)<1e-13;al=not ak
  D=dd(h,ak,al)
  d=(1/(2j*np.sin(h/2)));dp=-.5/np.tan(h/2)*d
  shifted={key(b|s if ak else b,b|s if al else b):d}
  # D'(n,h)/i (derivative fixed n)
  I0=padd((diffpow(shifted,mu),1),(D,-.5/(1j*np.tan(h/2))))
  r=padd((diffpow(D,mu),1),(I0,-2))
  return r if abs(ka)<1e-13 else padd((r,-1))
 dk=dd(ka,True,False);dl=dd(la,False,True);dkl=dd(ka+la,True,True)
 ab=padd((dkl,1/np.expm1(1j*ka)+.5),(dl,-np.exp(1j*ka/2)/np.expm1(1j*ka)))
 ba=padd((dkl,1/np.expm1(1j*la)+.5),(dk,-np.exp(1j*la/2)/np.expm1(1j*la)))
 return padd((ba,1),(ab,-1))
def meanZ(A,k,l,w):
 out=defaultdict(complex)
 for key,v in A.items():
  ax,az,bx,bz=key[:4];wt=1
  for i in range(4):wt*=sum(w*grid**key[8+i]*np.exp(1j*grid*(k[i]*((az>>i)&1)+l[i]*((bz>>i)&1))))
  out[(ax,0,bx,0)+key[4:8]+(0,)*4]+=v*wt
 return dict(out)
def meanX(A,k,l,w):
 out=0j
 for key,v in A.items():
  ax,az,bx,bz=key[:4];assert az==bz==0 and not any(key[8:]);wt=1
  for i in range(4):wt*=sum(w*grid**key[4+i]*np.exp(1j*grid*(k[i]*((ax>>i)&1)+l[i]*((bx>>i)&1))))
  out+=v*wt
 return out
def moveXZ(A):return {(0,key[0],0,key[2])+(0,)*4+key[4:8]:v for key,v in A.items()}
def origin(A):return sum(v for key,v in A.items()if not any(key[4:]))
def q2(k,l,mu,nu,rho,rooted=False):
 def fm(k,mu,which):
  A=padd(*[(first_path(k,mu,o,which),1/24)for o in perms]);return padd((meanZ(A,k0,l0,np.ones(n)/n),-1)),A
 global k0,l0;k0,l0=k,l
 a,u=fm(k,mu,0);b,v=fm(l,nu,1)
 r=padd(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])
 br=padd((meanZ(padd((r,1),(pmul(u,moveXZ(b)),1),(pmul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))
 za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)
 Z={(0,0,0,0)+ZERO:1}
 ac=padd((a,1),(Z,za));bc=padd((b,1),(Z,zb));brc=padd((br,1),(Z,zab),(b,-za),(a,zb))
 pa=np.exp(1j*k[rho]*L);pb=np.exp(1j*l[rho]*L)
 def D(k):return L if abs(k)<1e-13 else np.expm1(1j*k*L)/(2j*np.sin(k/2))
 x={(ALL,0,0,0)+ZERO:D(k[rho])}if mu==rho else {}
 y={(0,0,ALL,0)+ZERO:D(l[rho])}if nu==rho else {}
 if mu==nu==rho:
  ka=k[rho];la=l[rho];d=D(ka+la)
  if abs(ka)<1e-13 and abs(la)<1e-13:vrc=0
  elif abs(ka)<1e-13 or abs(la)<1e-13:
   h=la if abs(ka)<1e-13 else ka
   I0=sum((s+.5)*np.exp(1j*h*(s+.5))for s in range(L));vrc=L*D(h)-2*I0
   if abs(la)<1e-13:vrc=-vrc
  else:vrc=(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)
  rc={(ALL,0,ALL,0)+ZERO:vrc}
 else:rc={}
 AQ=padd((ac,1-pa),(x,1));BQ=padd((bc,1-pb),(y,1))
 Q2=padd((brc,1-pa*pb),(rc,1),(pmul(ac,y),-1),(pmul(bc,x),1),(pmul(padd((ac,1),(x,1)),bc),pb),(pmul(padd((bc,1),(y,1)),ac),-pa))
 qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)
 if rooted:
  ar=origin(ac);br1=origin(bc);br2=origin(brc)
  # (-h) Q (h' translated), including vector cross products
  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)
 return q2,qa,qb


n=3;L=3;grid=np.arange(n)-n//2;w0=np.array([.2,.6,.2]);w4=np.einsum('i,j,k,l->ijkl',w0,w0,w0,w0)
sh=(n+L,n,n,n);x=np.stack(np.meshgrid(np.arange(sh[0])-n//2,grid,grid,grid,indexing='ij'),axis=-1)
amp=.03;bmp=.04
cases=[((0,.31,.41,.53),(.17,-.19,.27,.13),0,0),((.23,.31,.41,.53),(0,-.19,.27,.13),0,0),((0,.31,.41,.53),(0,-.19,.27,.13),0,0),((.23,.31,.41,.53),(-.23,-.19,.27,.13),0,0),((0,.31,.41,.53),(.17,0,.27,.13),0,1)]
for k,l,mu,nu in cases:
 k=np.array(k);l=np.array(l);A=np.zeros((4,)+sh+(5,4));B=np.zeros_like(A)
 A[mu,...,1,1]=amp*np.cos(x@k+k[mu]/2+.35)
 B[nu,...,1,2]=bmp*np.cos(x@l+l[nu]/2+.21)
 qp,rp,_=bond(exp(A+B),L,n,w4);qm,rm,_=bond(exp(A-B),L,n,w4)
 for rooted,ref in [(False,(qp[2,3]-qm[2,3])/2),(True,(rp[2,3]-rm[2,3])/2)]:
  z=0j
  for a,b in it.product((1,-1),repeat=2):
   q,*_=q2(a*k,b*l,mu,nu,0,rooted)
   z+=q*np.exp(1j*(a*.35+b*.21))*amp*bmp/4
  print(mu,nu,k[mu],l[nu],rooted,'actual',ref,'Fourier',z,'err',abs(z-ref),flush=True)
  assert abs(z-ref)<1e-12

```

## Bare Wilson cubic Fourier supplier and common weak-unit conversion
For any oriented plaquette with midpoint positions x_j, direction μ_j and sign h_j=±1, use iσ quaternion generator basis. For three distinct color directions a=1,2,3, the scalar coefficient of three distinct ordered link insertions is +ε_{abc} h_i h_j h_k times wave phases (because (0,e_a)(0,e_b)=(−δ_ab,−e_a×e_b), third multiplication scalar +det). Same-link mixed two-color anticommutator vanishes, three-color symmetrized scalar vanishes. Thus price s=1−scalar U cubic is exact sum over i<j<k and all permutations of colors with minus signed determinant; multiply Fourier midpoint phases and amplitudes, then sum plane bonds and sites. This supplies literal bare Wilson cubic (not transported higher-stage curvature row r3). Independent numerical direct matrix exponentials at h=.003 mixed derivative agrees with approx values .05291143572043135,−.08157087298771545,−.008127535105074222 (errors1.82e−7,3.61e−7,2.62e−8), forbidden direction zero exactly. Runnable code follows.

**Weak coordinate convention**: Stationary uses inner product −½Tr XY; native orthonormal iσ coordinate u, Wilson price quadratic ½||curl u||². Ad(iσ_a)_{ib}=−2 ε_{ab i}=2 col[a]_{ib}, with earlier stripped spin code col[a]_{ib}=ε_{a i b}. Therefore to combine exact quaternion Q2/noise P3 and spin M/Y jets per native link u, multiply each stripped spin generator by2, equivalently use adjoint angle θ=2u with covariance C_θ=4 C_u and external θ=2u. If weak expansion uses ε=β^−½ and native u, the two W1/M1 spin vertices have combined color factor4 times stripped C_A=2. If using physical gauge coupling g_phys≈2ε, the conversion cancels with g_phys² relative to ε². The earlier selected spin scalar ratios were per stripped adjoint-angle derivatives, not a completed native weak-running number; no γ comparison until common β/weak units audited. Source curvature normalization and external read must remain in the same chosen units. Never add quaternion Q2 to spin θ derivative without this translation.

```python
import numpy as np,itertools as it
from scipy.linalg import expm
# SU2 quaternion antihermitian basis convention i sigma, product scalar triple +epsilon.
T=np.array([[[0,1j],[1j,0]],[[0,1],[-1,0]],[[1j,0],[0,-1j]]],complex)
def plaq(mu,nu):
 e=np.eye(4);return [(mu,e[mu]/2,1),(nu,e[mu]+e[nu]/2,1),(mu,e[nu]+e[mu]/2,-1),(nu,e[nu]/2,-1)]
def priceCubic(links,k,dirs,amps=None):
 if amps is None:amps=[1,1,1]
 out=0j
 for pos in it.combinations(range(len(links)),3):
  for p in it.permutations(range(3)):
   sg=(-1)**sum(p[i]>p[j]for i in range(3)for j in range(i+1,3))
   v=-sg
   for j,a in zip(pos,p):
    d,x,h=links[j]
    if d!=dirs[a]:v=0;break
    v*=h*amps[a]*np.exp(1j*np.asarray(k[a])@x)
   out+=v
 return out
def direct(links,k,dirs,t,phases,amps):
 U=np.eye(2,dtype=complex)
 for d,x,h in links:
  A=np.zeros((2,2),complex)
  for a in range(3):
   if d==dirs[a]:A+=h*t[a]*amps[a]*np.cos(np.asarray(k[a])@x+phases[a])*T[a]
  U=U@expm(A)
 return 1-np.trace(U).real/2
k=np.array([[.23,.31,.41,.53],[.17,-.19,.27,.13],[-.4,-.12,-.68,-.66]])
phases=[.35,.21,-.18];amps=[.7,.4,.8]
for dirs in [(0,1,0),(0,0,1),(1,0,1),(0,1,2)]:
 links=plaq(0,1);ref=0j
 for sign in it.product((1,-1),repeat=3):
  ref+=priceCubic(links,k*np.array(sign)[:,None],dirs,amps)*np.exp(1j*np.dot(sign,phases))/8
 for h in [1e-2,3e-3]:
  num=sum(np.prod(sign)*direct(links,k,dirs,h*np.array(sign),phases,amps)for sign in it.product((1,-1),repeat=3))/(8*h**3)
  print(dirs,h,ref,num,abs(num-ref))

```

## Fast moment table
Precompute both uniform and smoothing one-dimensional moments for the 4 combinations of wave-mask occupation (k only, l only, both, neither), degree powers0..2 and each axis. Then each sparse dictionary monomial average costs four table multiplications instead of evaluating exp on every site. Exact J6 n55 fixture unchanged −.0010184837453052604. Actual single-thread 100 general random-momentum Q2 queries 0.876 s; ≈8.8 ms/query in Python. A full 81² alias ×16 direction ×4 bond group naive >1h per external loop momentum, so next step vectorized alias convolution/grouped matrix contractions (fixed external soft momentum only principal mean alias contributes at read order) are important. Under scalar covariance structure each mixed moment depends alias combination, permitting reindex/FFT; no claim implemented complete large sum yet.
```python
import numpy as np,itertools as it
from collections import defaultdict
from math import pi
L=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2
w=np.array([1.])
for _ in range(J):w=np.convolve(w,np.ones(L)/L)
w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.
def add(*args):
 out=defaultdict(complex)
 for D,c in args:
  for key,v in D.items():out[key]+=c*v
 return dict(out)
def mul(A,B):
 out=defaultdict(complex)
 for a,u in A.items():
  for b,v in B.items():
   assert not any(x&y for x,y in zip(a[:4],b[:4]))
   out[tuple(x|y for x,y in zip(a[:4],b[:4]))+tuple(x+y for x,y in zip(a[4:],b[4:]))]+=u*v
 return dict(out)

ZERO=(0,)*8
def diffpow(A,mu):
 out=defaultdict(complex)
 for key,v in A.items():
  a=list(key);a[8+mu]+=1;out[tuple(a)]+=v
  b=list(key);b[4+mu]+=1;out[tuple(b)]-=v
 return dict(out)
def first_path(k,mu,order,which):
 before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;b=before
 def key(mask):return ((ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask))+ZERO
 if abs(k[mu])<1e-13:return diffpow({key(b):1},mu)
 c=1/(2j*np.sin(k[mu]/2))
 return {key(b|s):c,key(b):-c}
def second_path(k,l,mu,nu,order):
 u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)
 if mu!=nu:return mul(u,v) if order.index(nu)<order.index(mu) else add((mul(u,v),-1))
 b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu
 def key(a,c):return (ALL^a,a,ALL^c,c)+ZERO
 ka,la=k[mu],l[mu]
 def dd(x,ak,al):
  if abs(np.expm1(1j*x))<1e-13:return diffpow({key(b,b):int(round(np.cos(x/2)))},mu)
  return {key(b|s if ak else b,b|s if al else b):1/(2j*np.sin(x/2)),key(b,b):-1/(2j*np.sin(x/2))}
 if abs(ka)<1e-13 and abs(la)<1e-13:return {}
 if abs(ka)<1e-13 or abs(la)<1e-13:
  h=la if abs(ka)<1e-13 else ka
  ak=abs(la)<1e-13;al=not ak
  D=dd(h,ak,al)
  d=(1/(2j*np.sin(h/2)));dp=-.5/np.tan(h/2)*d
  shifted={key(b|s if ak else b,b|s if al else b):d}
  # D'(n,h)/i (derivative fixed n)
  I0=add((diffpow(shifted,mu),1),(D,-.5/(1j*np.tan(h/2))))
  r=add((diffpow(D,mu),1),(I0,-2))
  return r if abs(ka)<1e-13 else add((r,-1))
 dk=dd(ka,True,False);dl=dd(la,False,True);dkl=dd(ka+la,True,True)
 ab=add((dkl,1/np.expm1(1j*ka)+.5),(dl,-np.exp(1j*ka/2)/np.expm1(1j*ka)))
 ba=add((dkl,1/np.expm1(1j*la)+.5),(dk,-np.exp(1j*la/2)/np.expm1(1j*la)))
 return add((ba,1),(ab,-1))
def meanZ(A,k,l,w):
 out=defaultdict(complex)
 for key,v in A.items():
  ax,az,bx,bz=key[:4];wt=1
  for i in range(4):wt*=MOM[int(w is w0),i,(az>>i)&1,(bz>>i)&1,key[8+i]]
  out[(ax,0,bx,0)+key[4:8]+(0,)*4]+=v*wt
 return dict(out)
def meanX(A,k,l,w):
 out=0j
 for key,v in A.items():
  ax,az,bx,bz=key[:4];assert az==bz==0 and not any(key[8:]);wt=1
  for i in range(4):wt*=MOM[int(w is w0),i,(ax>>i)&1,(bx>>i)&1,key[4+i]]
  out+=v*wt
 return out
def moveXZ(A):return {(0,key[0],0,key[2])+(0,)*4+key[4:8]:v for key,v in A.items()}
def origin(A):return sum(v for key,v in A.items()if not any(key[4:]))
def q2(k,l,mu,nu,rho,rooted=False):
 global MOM
 p=np.arange(3);freq=k[:,None,None]*np.arange(2)[None,:,None]+l[:,None,None]*np.arange(2)[None,None,:]
 F=np.exp(1j*freq[...,None]*grid);W=np.array([np.ones(n)/n,w0])[:,None,:]*grid[None,None,:]**p[None,:,None]
 MOM=np.einsum('iabh,oph->oiabp',F,W)
 def fm(k,mu,which):
  A=add(*[(first_path(k,mu,o,which),1/24)for o in perms]);return add((meanZ(A,k0,l0,np.ones(n)/n),-1)),A
 global k0,l0;k0,l0=k,l
 a,u=fm(k,mu,0);b,v=fm(l,nu,1)
 r=add(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])
 br=add((meanZ(add((r,1),(mul(u,moveXZ(b)),1),(mul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))
 za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)
 Z={(0,0,0,0)+ZERO:1}
 ac=add((a,1),(Z,za));bc=add((b,1),(Z,zb));brc=add((br,1),(Z,zab),(b,-za),(a,zb))
 pa=np.exp(1j*k[rho]*L);pb=np.exp(1j*l[rho]*L)
 def D(k):return L*int(round(np.cos(k/2))) if abs(np.expm1(1j*k))<1e-13 else np.expm1(1j*k*L)/(2j*np.sin(k/2))
 x={(ALL,0,0,0)+ZERO:D(k[rho])}if mu==rho else {}
 y={(0,0,ALL,0)+ZERO:D(l[rho])}if nu==rho else {}
 if mu==nu==rho:
  ka=k[rho];la=l[rho];d=D(ka+la)
  if abs(ka)<1e-13 and abs(la)<1e-13:vrc=0
  elif abs(ka)<1e-13 or abs(la)<1e-13:
   h=la if abs(ka)<1e-13 else ka
   I0=sum((s+.5)*np.exp(1j*h*(s+.5))for s in range(L));vrc=L*D(h)-2*I0
   if abs(la)<1e-13:vrc=-vrc
  else:vrc=(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)
  rc={(ALL,0,ALL,0)+ZERO:vrc}
 else:rc={}
 AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))
 Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))
 qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)
 if rooted:
  ar=origin(ac);br1=origin(bc);br2=origin(brc)
  # (-h) Q (h' translated), including vector cross products
  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)
 return q2,qa,qb


# color tensor query along coarse bond rho, for two single-component fine waves + optional coarse frame amplitudes.
# All frame and B amplitudes are at coarse-root origin; pure B is midpoint coarse bond value.
def pairZ(k,l,mu,nu,rho,Ca,Cb,aa=1,ab=1,rooted=False):
 q,qa,qb=q2(k,l,mu,nu,rho,rooted)
 q*=aa*ab;qa*=aa;qb*=ab
 pa=np.exp(1j*k[rho]*L);pb=np.exp(1j*l[rho]*L)
 z1a=qa+(1-pa)*Ca;z1b=qb+(1-pb)*Cb
 z2=q-Ca*qb+Cb*qa+(Ca+qa)*pb*Cb-(Cb+qb)*pa*Ca
 return z1a,z1b,z2
# one complete noise cubic coefficient query for color1,2,3, with X_a=(k,mu,amp,C,B_rho).
def noiseCubic(X,Y,Z,rho,kappa=1):
 def pair(A,B):
  k,mu,aa,C,B1=A;l,nu,ab,D,B2=B
  za,zb,z=pairZ(k,l,mu,nu,rho,C,D,aa,ab)
  return za,zb,z
 za,zb,zab=pair(X,Y);_,zc,zac=pair(X,Z);_,_,zbc=pair(Y,Z)
 return -kappa*((X[4]-za)*zbc-(Y[4]-zb)*zac+(Z[4]-zc)*zab)

import time
k=np.array([2*pi*5/126,0,0,0]);l=np.array([0,2*pi*6/126,0,0]);z=0j
for a,b in it.product((1,-1),repeat=2):
 q,*_=q2(a*k,b*l,2,0,2,True);z+=q*np.exp(1j*(a*.35+b*.21))*.03*.04/4
print('check',z);assert abs(z+.0010184837453052595)<1e-13
rng=np.random.default_rng(833);t=time.perf_counter()
for i in range(100):
 k=rng.uniform(-pi,pi,4);l=rng.uniform(-pi,pi,4);q2(k,l,i%4,(i//4)%4,(i//16)%4)
print('100 queries',time.perf_counter()-t)

```

## 81×81 vectorized alias-pair Q2 query
Vectorize every sparse mask coefficient over two alias arrays. For generic external momentum with all directional sums nonzero, no polynomial zero branches needed; moments are exact centered Dirichlet n-box and J-fold L-box symbols, reducing allocation and CPU. Tested all 81² pair outputs for three (μ,ν,ρ) choices at P=(.51,.39,.33,.21), external soft p=(.021,.013,.016,.019), L3. Rooted matrix norms74.60495069,121.56357906,79.38129322; independent scalar spot checks at four alias pairs each pass <1e−11. Total 1.79 s for three groups (~.5s direction pair), making all-bond 64 group finite noise tensor ~30–40s at one loop momentum rather than hour. Exact removable-zero scalar fallback currently separate; near exceptional momenta need vectorized polynomial branches or consistent directed soft limit. Full nonlinear actual conditional gauge mean not yet evaluated. Code:
```python
import numpy as np,itertools as it
from collections import defaultdict
from math import pi
L=3;J=6;ALL=15;perms=list(it.permutations(range(4)));n=((2*J+6)*L)|1;grid=np.arange(n)-n//2
w=np.array([1.])
for _ in range(J):w=np.convolve(w,np.ones(L)/L)
w0=np.zeros(n);z0=(n-len(w))//2;w0[z0:z0+len(w)]=w
# dictionary key (kx,kz,lx,lz), each mask with wave coordinates.
def add(*args):
 out=defaultdict(complex)
 for D,c in args:
  for key,v in D.items():out[key]+=c*v
 return dict(out)
def mul(A,B):
 out=defaultdict(complex)
 for a,u in A.items():
  for b,v in B.items():
   assert not any(x&y for x,y in zip(a,b))
   out[tuple(x|y for x,y in zip(a,b))]+=u*v
 return dict(out)
def first_path(k,mu,order,which):
 before=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu;c=1/(2j*np.sin(k[...,mu]/2));a=before|s;b=before
 def key(mask):return (ALL^mask,mask,0,0) if which==0 else (0,0,ALL^mask,mask)
 return {key(a):c,key(b):-c}
def second_path(k,l,mu,nu,order):
 u=first_path(k,mu,order,0);v=first_path(l,nu,order,1)
 if mu!=nu:return mul(u,v) if order.index(nu)<order.index(mu) else add((mul(u,v),-1))
 # r=BA−AB, same-axis D formula with prefix. D_{k+l} − e^{ik/2} D_l etc.
 b=sum(1<<x for x in order[:order.index(mu)]);s=1<<mu
 def key(a,c):return (ALL^a,a,ALL^c,c)
 dk={key(b|s,b):1/(2j*np.sin(k[...,mu]/2)),key(b,b):-1/(2j*np.sin(k[...,mu]/2))}
 dl={key(b,b|s):1/(2j*np.sin(l[...,mu]/2)),key(b,b):-1/(2j*np.sin(l[...,mu]/2))}
 dkl={key(b|s,b|s):1/(2j*np.sin((k[...,mu]+l[...,mu])/2)),key(b,b):-1/(2j*np.sin((k[...,mu]+l[...,mu])/2))}
 ab=add((dkl,1/np.expm1(1j*k[...,mu])+.5),(dl,-np.exp(1j*k[...,mu]/2)/np.expm1(1j*k[...,mu])))
 ba=add((dkl,1/np.expm1(1j*l[...,mu])+.5),(dk,-np.exp(1j*l[...,mu]/2)/np.expm1(1j*l[...,mu])))
 return add((ba,1),(ab,-1))
def meanZ(A,k,l,w):
 out=defaultdict(complex)
 for (ax,az,bx,bz),v in A.items():
  wt=1
  for i in range(4):wt=wt*MOM[int(w is w0),i,(az>>i)&1,(bz>>i)&1]
  out[ax,0,bx,0]+=v*wt
 return dict(out)
def meanX(A,k,l,w):
 out=0j
 for (ax,az,bx,bz),v in A.items():
  assert az==bz==0
  wt=1
  for i in range(4):wt=wt*MOM[int(w is w0),i,(ax>>i)&1,(bx>>i)&1]
  out+=v*wt
 return out
def moveXZ(A):return {(0,ax,0,bx):v for(ax,az,bx,bz),v in A.items()}
def q2v(k,l,mu,nu,rho,rooted=False):
 global MOM
 freq=k[..., :,None,None]*np.arange(2)[None,:,None]+l[..., :,None,None]*np.arange(2)[None,None,:]
 freq=(freq+pi)%(2*pi)-pi
 uni=np.sinc(n*freq/(2*pi))/np.sinc(freq/(2*pi)); wei=(np.sinc(L*freq/(2*pi))/np.sinc(freq/(2*pi)))**J
 MOM=np.moveaxis(np.stack([uni,wei],axis=-4),(-4,-3,-2,-1),(0,1,2,3))
 def fm(k,mu,which):
  A=add(*[(first_path(k,mu,o,which),1/24)for o in perms]);return add((meanZ(A,k0,l0,np.ones(n)/n),-1)),A
 global k0,l0;k0,l0=k,l
 a,u=fm(k,mu,0);b,v=fm(l,nu,1)
 r=add(*[(second_path(k,l,mu,nu,o),1/24)for o in perms])
 br=add((meanZ(add((r,1),(mul(u,moveXZ(b)),1),(mul(v,moveXZ(a)),-1)),k,l,np.ones(n)/n),-1))
 za=-meanX(a,k,l,w0);zb=-meanX(b,k,l,w0);zab=-meanX(br,k,l,w0)
 Z={(0,0,0,0):1}
 ac=add((a,1),(Z,za));bc=add((b,1),(Z,zb));brc=add((br,1),(Z,zab),(b,-za),(a,zb))
 pa=np.exp(1j*k[...,rho]*L);pb=np.exp(1j*l[...,rho]*L)
 def D(k):return np.expm1(1j*k*L)/(2j*np.sin(k/2))
 x={(ALL,0,0,0):D(k[...,rho])}if mu==rho else {}
 y={(0,0,ALL,0):D(l[...,rho])}if nu==rho else {}
 if mu==nu==rho:
  ka=k[...,rho];la=l[...,rho];d=D(ka+la)
  rc={(ALL,0,ALL,0):(d-np.exp(1j*la/2)*D(ka))/np.expm1(1j*la)-(d-np.exp(1j*ka/2)*D(la))/np.expm1(1j*ka)}
 else:rc={}
 AQ=add((ac,1-pa),(x,1));BQ=add((bc,1-pb),(y,1))
 Q2=add((brc,1-pa*pb),(rc,1),(mul(ac,y),-1),(mul(bc,x),1),(mul(add((ac,1),(x,1)),bc),pb),(mul(add((bc,1),(y,1)),ac),-pa))
 qa=meanX(AQ,k,l,w0);qb=meanX(BQ,k,l,w0);q2=meanX(Q2,k,l,w0)
 if rooted:
  ar=sum(ac.values());br1=sum(bc.values());br2=sum(brc.values())
  # (-h) Q (h' translated), including vector cross products
  q2+=(-1+pa*pb)*br2 + ar*qb-br1*qa -(-ar+qa)*(pb*br1)+(-br1+qb)*(pa*ar)
 return q2,qa,qb

import time
al=np.array(list(it.product(range(-1,2),repeat=4)));P=np.array([.51,.39,.33,.21]);p=np.array([.021,.013,.016,.019]);K=(P+2*pi*al)/L;V=(-P+p+2*pi*al)/L
t=time.perf_counter()
for mu,nu,rho in [(0,0,1),(0,1,0),(1,3,3)]:
 res=q2v(K[:,None,:],V[None,:,:],mu,nu,rho,True)[0];print(mu,nu,rho,res.shape,np.linalg.norm(res),'elapsed',time.perf_counter()-t,flush=True)
 for i,j in [(0,0),(40,40),(80,7),(15,63)]:
  chk=q2v(K[i],V[j],mu,nu,rho,True)[0];assert abs(chk-res[i,j])<1e-11,(i,j,chk,res[i,j])

```
## Exact gradient correction avoids summing external root-mean aliases
November pinned pp73 (8.36),78 (9.5)–(9.6): actual rooted tree mean A_tr=A0+dφ, φ_x=−ψ_y(A0)−Σ_{e∈tree(Ly,x)}sign(e)(A0)_e, Qr A_tr=Q1 A0. Fine linear gauge tangent convention −d u. Under t_x=e^{−tφ_x}, transformed link log of exp(sZ+tA0) has linear sZ+tA_tr and mixed st coefficient 𝔅_φ(Z)=−½[φ_x+φ_{x+μ},Z] by BCH; in native quaternion vector basis this equals (φ_x+φ_end)×Z. Root predictor exact covariance under same gauge uses root φ and output 𝔅_{φroots}(Qr1 Z). Comparing mixed logs gives exact identity

Qr2(Z,A_tr)=Qr2(Z,A0)+𝔅_{φroots}(Qr1 Z)−Qr1(𝔅_φ Z).

No external high alias gradient assumption. At soft external momentum transverse quotient A0 principal plus high filtering, the gradient from tree fixing can be handled exactly via this first-derivative correction and local root φ values, not full Q2 queries for each external gradient alias. Both B-variation in cubic noise action and covariance on fixed tree must still use actual A_tr. Wilson bare and full gauge base action have an analogous identity from exact gauge invariance under the same affine-to-nonlinear link transformation (variation along gradient fixed by quadratic Hessian and 𝔅 cross term). Do not transform only scalar noise or only spin source as if grouped coefficient independently invariant; use rooted Q and actual gauge mean in all terms. This simplifies full noise Hessian without claiming root-slice complete spin source grade2 closure.

## Independent replay of this supplement

The preceding three supplementary Python blocks were also executed on a separate research lane. Bare Wilson cubic direct finite differences converged quadratically as h decreased from .01 to .003 (largest absolute discrepancy 3.62e−7 at .003), the fast scalar n55 query reproduced the earlier value and 100 general queries completed, and each of the three vectorized 81×81 alias matrices agreed with its four explicit scalar spots (12 total), at the stated 1e−11 comparison tolerance. The vectorized generic moment tests do not replace the separate removable-zero scalar tests above. No uniform native stationary normalization or full D01 criterion result is asserted.
