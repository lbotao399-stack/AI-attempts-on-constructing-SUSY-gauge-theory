"""Directed finite discrete Fourier enclosure of the transmitted top local
Wilson-vs-base quartic seed direction.  It is NOT the entire inherited r4,
NOT the full stationary h_E, and does NOT instantiate a selected physical fit.
L=3,J=6,n=96,kappa=1 are arithmetic flat structural geometry defaults;
original first-step Wilson seed multiplier (1-c_d)/8 is left symbolic.
Periodized flat row only; full admitted nonlinear side/delay not asserted.
"""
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
for st in range(0,len(idx),batch):
    rr=idx[st:st+batch]
    pp=get(ph,rr);cc=get(ch,rr)
    # per alias: actual product b_L^J of all four centered boxes.
    k=stack([get(qh,(rr[:,i,None],aliases[None,:,i])) for i in range(4)],2)
    ratio4=stack([get(ratio,(rr[:,i,None],aliases[None,:,i])) for i in range(4)],2)
    box4=[get(boxpow,(rr[:,i,None],aliases[None,:,i])) for i in range(4)]
    bb=I(1)
    for z in box4:bb=M(bb,z)
    f=M(ratio4,(bb[0][:,:,None],bb[1][:,:,None]))
    den=isum(sq(k),axis=2)
    inv=D(I(1),den)
    # G'_i=kappa^-1 + sum f_i^2 Delta_l^-1 /L^4
    G=A(D(I(kap_den),I(kap_num)),divint(isum(M(sq(f),(inv[0][:,:,None],inv[1][:,:,None])),axis=1),L**4))
    E=D(I(1),G);Ep=M(E,pp);rho=isum(M(Ep,pp),axis=1)
    Ms=[]
    for i,j in planes:
        c=M(get(cc,(slice(None),i)),get(cc,(slice(None),j)))
        hi=N(M(c,get(pp,(slice(None),j))));hj=M(c,get(pp,(slice(None),i)))
        alpha=D(A(M(get(Ep,(slice(None),i)),hi),M(get(Ep,(slice(None),j)),hj)),rho)
        row=[]
        for k0 in range(4):
            h=hi if k0==i else hj if k0==j else I(0)
            row.append(S(M(get(E,(slice(None),k0)),h),M(get(Ep,(slice(None),k0)),alpha)))
        Ms.append(stack(row,1))
    mm=stack(Ms,2)
    y1=M((f[0][:,:,:,None],f[1][:,:,:,None]),(mm[0][:,None,:,:],mm[1][:,None,:,:]))
    samecomp=[];shares=[]
    for i,j in planes:
        w=S(M((k[0][:,:,i,None],k[1][:,:,i,None]),get(y1,(slice(None),slice(None),j,slice(None)))),M((k[0][:,:,j,None],k[1][:,:,j,None]),get(y1,(slice(None),slice(None),i,slice(None)))))
        w=divint(M(w,(inv[0][:,:,None],inv[1][:,:,None])),L**4)
        a=sq(w)
        for b,(r,s) in enumerate(planes):
            term=isum(get(a,(slice(None),slice(None),b)),axis=1)
            (samecomp if ((i,j)==(r,s) or len({i,j}&{r,s})==0) else shares).append(term)
    v=S(divint(isum(stack(samecomp,1),axis=1),3),divint(isum(stack(shares,1),axis=1),6))
    weighted=M(v,I(weight[st:st+len(rr)]))
    sums.append(isum(weighted))
total=divint(M(I(10),isum(stack(sums,0))),n**4)
print("STRUCTURAL flat periodic fixture L,J,n,kappa =",L,J,n,(kap_num,kap_den),"nonzero orbits",len(idx),"weight",sum(weight)+1)
print("DIRECTED transmitted repeated-plaquette h_E:",float(total[0]),float(total[1]))
print("Actual top seed local mismatch multiplier symbolic (1-c_d)/8 only; no full r4/h_E or selected fit.")
