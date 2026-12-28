"""Directed actual first-step full E-mirror source lower K^O2:K^S0, all momenta and colors; not full h_E or selected hierarchy."""
import itertools, math, sys, numpy as np
L=int(sys.argv[1]) if len(sys.argv)>1 else 3
J=int(sys.argv[2]) if len(sys.argv)>2 else 6
n=int(sys.argv[3]) if len(sys.argv)>3 else 96
kap_num=int(sys.argv[4]) if len(sys.argv)>4 else 1
kap_den=int(sys.argv[5]) if len(sys.argv)>5 else 1
assert L==3, "this check uses exact L3 centered box"
assert J%2==0 and J>=6 and n%2==0 and kap_num>0 and kap_den>0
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
# Exact one-dimensional momentum tables. Use p in [0,pi], midpoint
# link phases remove the forward line phase: f_i=b^J p_hat_i/q_hat_i.
idx1=np.arange(n//2+1,dtype=np.float64)
p=M(PI,D(I(2*idx1),I(n)))
ph=M(I(2),trig(divint(p,2),False));ph=where(idx1==0,I(0),ph)
ch=trig(divint(p,2),True);ch=where(idx1==n//2,I(0),ch)
lvec=np.arange(-1,2,dtype=np.float64)
qq=divint(A((p[0][:,None],p[1][:,None]),M(I(2*lvec[None,:]),PI)),L)
qh=M(I(2),trig(divint(qq,2),False))
zero=(idx1[:,None]==0)&(lvec[None,:]==0);qh=where(zero,I(0),qh)
safe=where(zero,I(1),qh)
ratio=D((ph[0][:,None],ph[1][:,None]),safe);ratio=where(zero,I(L),ratio)
box=divint(A(I(1),M(I(2),trig(qq,True))),3)
box=where((idx1[:,None]==0)&(lvec[None,:]!=0),I(0),box)
boxpow=pospow(sq(box),J//2)
aliases=np.array(list(itertools.product(range(3),repeat=4)))
planes=list(itertools.combinations(range(4),2))
idx=[];weight=[]
for r in itertools.combinations_with_replacement(range(n//2+1),4):
    # all periodic modes, actual zero and Nyquist multiplicity one.
    w=math.factorial(4)
    for j in set(r):w//=math.factorial(r.count(j))
    w*=2**sum(0<j<n//2 for j in r)
    if any(r):idx.append(r);weight.append(w)
assert sum(weight)+1==n**4
idx=np.array(idx);weight=np.array(weight)
sums=[];batch=200

from collections import defaultdict
# Integer r0,r1,r2 coefficients: for perpendicular helicity r1 is i times integer.
# A tuple (i, two times midpoint) is the true oriented link position.
def clov(i,j,perp):
    out=defaultdict(lambda:[0,0,0])
    A=lambda x,k: -x[1] if k==0 else -x[2] if k==3 else 0
    for si in (-1,1):
      for sj in (-1,1):
        x=[0]*4;pref=0;lst=[]
        for k,s in ((i,si),(j,sj),(i,-si),(j,-sj)):
          if s==1:
            low=x.copy();th=pref;pref+=A(low,k);x[k]+=1
          else:
            x[k]-=1;low=x.copy();pref-=A(low,k);th=pref
          lst.append((k,s,low,th))
        for k,s,low,th in lst:
          r=tuple(2*low[a]+int(a==k) for a in range(4)); w=s*si*sj
          z=2*th-pref
          v=(2*w,2*w*z,-w*z*z) if perp else (2*w,0,-w*pref*pref)
          for a in range(3):out[k,r][a]+=v[a]
    return out
def combo(a,b,sg):
    return {r:[a.get(r,[0,0,0])[j]+sg*b.get(r,[0,0,0])[j] for j in range(3)] for r in a.keys()|b.keys()}
T=defaultdict(int)
for perp,colors in [(False,1),(True,2)]:
  for r,sg in [(combo(clov(0,1,perp),clov(2,3,perp),1),1),(combo(clov(0,2,perp),clov(1,3,perp),-1),-1)]:
    for (i,x),a in r.items():
      for (j,y),b in r.items():
        delta=tuple(y[k]-x[k] for k in range(4))
        T[i,j,delta]+=sg*colors*(a[0]*b[2]+a[2]*b[0]+a[1]*b[1])
T={k:v for k,v in T.items() if v}
# Axis checks independently known from signed parallel and opposite-color rows.
# Midpoint differences on diagonal have even r1, so phase cos(p*r1/2) exact.
for pindex,target in [(1,-64),(2,256)]:
    q=0
    for (i,j,r),v in T.items():
        if i==j and i!=1:
            assert r[1]%2==0
            q+=v*[1,0,-1,0][(pindex*r[1]//2)%4]
    assert q==target,(pindex,q,target)
print('PASS2 exact axis source-color checks')
# Full orbit average: signed axis permutation acts on midpoint-vector basis
# by the corresponding signed orthogonal matrix. Include duplicate group
# elements (fixed points) with their full weights.
U=defaultdict(int)
for pi in itertools.permutations(range(4)):
 for s in itertools.product((-1,1),repeat=4):
  for (i,j,r),v in T.items():
    z=[0]*4
    for k in range(4):z[pi[k]]=s[k]*r[k]
    U[pi[i],pi[j],tuple(z)]+=s[i]*s[j]*v
U={k:v for k,v in U.items() if v}
# Verify exact reality and parity before using product trigonometric reduction.
for (i,j,r),v in U.items():
 assert U.get((j,i,tuple(-a for a in r)))==v
 for k in range(4):
    z=list(r);z[k]=-z[k];sg=-1 if (i==k)^(j==k) else 1
    assert U.get((i,j,tuple(z)),0)==sg*v
# Collapse sign-orbits of the Fourier differences: diagonal even cos products;
# offdiagonal odd sin i*sin j carries minus sign. Each nonzero r axis doubles.
V={}
for (i,j,r),v in U.items():
 if min(r)<0:continue
 if i!=j and (r[i]==0 or r[j]==0):assert v==0
 mul=2**sum(a>0 for a in r)
 V[i,j,r]=v*mul*(1 if i==j else -1)
print('raw coefficient terms',len(T),'averaged terms',len(U),'sign collapsed',len(V))
# exp(i k p/2) via recurrence, avoiding range issues.
cs={0:I(np.ones_like(idx1))};ss={0:I(np.zeros_like(idx1))}
c1=ch;s1=divint(ph,2)
for k in range(1,max(max(r) for i,j,r in V)+1):
 cs[k]=S(M(cs[k-1],c1),M(ss[k-1],s1))
 ss[k]=A(M(ss[k-1],c1),M(cs[k-1],s1))
# same actual transverse K0 as primary seed script.
sums=[]
for st in range(0,len(idx),batch):
 rr=idx[st:st+batch]
 pp=get(ph,rr)
 k=stack([get(qh,(rr[:,i,None],aliases[None,:,i])) for i in range(4)],2)
 ratio4=stack([get(ratio,(rr[:,i,None],aliases[None,:,i])) for i in range(4)],2)
 bb=I(1)
 for i in range(4):bb=M(bb,get(boxpow,(rr[:,i,None],aliases[None,:,i])))
 f=M(ratio4,(bb[0][:,:,None],bb[1][:,:,None]))
 den=isum(sq(k),axis=2); inv=D(I(1),den)
 G=A(D(I(kap_den),I(kap_num)),divint(isum(M(sq(f),(inv[0][:,:,None],inv[1][:,:,None])),axis=1),L**4))
 E=D(I(1),G);Ep=M(E,pp);rho=isum(M(Ep,pp),axis=1)
 km={}
 for i in range(4):
  for j in range(4):
   km[i,j]=S(get(E,(slice(None),i)) if i==j else I(0),D(M(get(Ep,(slice(None),i)),get(Ep,(slice(None),j))),rho))
 rows={}
 for (i,j,r),v in V.items():
   term=I(v)
   for a in range(4):
    table=ss if i!=j and a in (i,j) else cs
    term=M(term,get(table[r[a]],rr[:,a]))
   rows[i,j]=A(rows.get((i,j),I(0)),term)
 vals=[M(a,km[i,j]) for (i,j),a in rows.items()]
 w=M(isum(stack(vals,1),axis=1),I(weight[st:st+len(rr)]))
 sums.append(isum(w))
# 1/2 original physical source b² factor, 64 row scale, 384 group count
value=divint(isum(stack(sums,0)),2*64*384*n**4)
print('STRUCTURE',L,J,n,kap_num,kap_den,'orbits',len(idx),'weight',sum(weight)+1)
print('DIRECTED FULL SOURCE-LOWER K^O2:K^S0',float(value[0]),float(value[1]))
