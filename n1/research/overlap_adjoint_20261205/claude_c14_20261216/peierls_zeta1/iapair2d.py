# 2D U(1) overlap toy (fundamental, Wilson r=1, mass -1, antiperiodic in direction 2).
# U' : exterior instanton I_ext + anti-instanton A_ext (Q=0), box = vacuum filling.
# U  : U' times exp(i da), da supported on the interior links of the box, box flux +2pi (Q=1).
# X = p_red(U)/p_0(U'), p = prod_{nonzero eig} |lambda|^{1/2}  (repo convention p_0=|det D|^{1/2}).
import sys, time, numpy as np
t0=time.time()
s1=np.array([[0,1],[1,0]],complex); s2=np.array([[0,-1j],[1j,0]]); s3=np.diag([1.,-1.]).astype(complex)
G=[s1,s2]; I2=np.eye(2)
def idx(x1,x2,N): return (x1%N)+N*(x2%N)
def plaq_links(N):
    # plaquette p at x: +a1(x) +a2(x+1) -a1(x+2) -a2(x); link index: mu*N^2+site
    L=[]
    for x2 in range(N):
        for x1 in range(N):
            L.append([(0*N*N+idx(x1,x2,N),1),(1*N*N+idx(x1+1,x2,N),1),(0*N*N+idx(x1,x2+1,N),-1),(1*N*N+idx(x1,x2,N),-1)])
    return L
def curlmat(N,links=None,plaqs=None):
    PL=plaq_links(N); nl=2*N*N
    C=np.zeros((N*N,nl))
    for p,lst in enumerate(PL):
        for l,s in lst: C[p,l]+=s
    if plaqs is not None: C=C[plaqs]
    if links is not None: C=C[:,links]
    return C
def bump(N,c,w):
    x1,x2=np.meshgrid(np.arange(N),np.arange(N),indexing='xy')  # x2 rows
    # plaquette centre at x+0.5
    d1=(x1+0.5-c[0]+N/2)%N-N/2; d2=(x2+0.5-c[1]+N/2)%N-N/2
    g=np.exp(-(d1**2+d2**2)/(2*w*w)); return (g/g.sum()).reshape(-1)  # index x1+N*x2
def torus_field(N,charges,w):
    th=np.zeros(N*N)
    for (c,q) in charges: th+=2*np.pi*q*bump(N,c,w)
    assert abs(th.sum())<1e-9
    C=curlmat(N); a=np.linalg.lstsq(C,th,rcond=None)[0]
    return a
def box_sets(N,c,s):
    # box plaquettes: lower-left corners x in [c-s/2, c+s/2)  ; interior links: links all of whose plaquettes are box plaquettes
    P=set(); 
    for x2 in range(c[1]-s//2,c[1]+s//2):
        for x1 in range(c[0]-s//2,c[0]+s//2): P.add(idx(x1,x2,N))
    PL=plaq_links(N); cnt={}
    for p,lst in enumerate(PL):
        for l,_ in lst: cnt.setdefault(l,[]).append(p)
    links=[l for l,ps in cnt.items() if all(p in P for p in ps)]
    return sorted(P),sorted(links)
def box_da(N,c,s,w):
    P,links=box_sets(N,c,s)
    g=bump(N,(c[0],c[1]),w)[P]; g=g/g.sum()
    src=2*np.pi*g; p0=P.index(idx(c[0],c[1],N)); src[p0]-=2*np.pi
    C=curlmat(N,links,P); sol=np.linalg.lstsq(C,src,rcond=None)[0]
    da=np.zeros(2*N*N); da[links]=sol
    return da,len(links),np.abs(C@sol-src).max()
def plaq_angles(N,a):
    C=curlmat(N); th=C@a; return (th+np.pi)%(2*np.pi)-np.pi
def overlap(N,a):
    n=N*N; DW=np.zeros((2*n,2*n),complex)
    for x2 in range(N):
        for x1 in range(N):
            x=idx(x1,x2,N)
            DW[2*x:2*x+2,2*x:2*x+2]+=2*I2
            for mu in range(2):
                y1,y2=(x1+1,x2) if mu==0 else (x1,x2+1)
                y=idx(y1,y2,N); ph=np.exp(1j*a[mu*n+x])
                if mu==1 and x2==N-1: ph=-ph
                DW[2*x:2*x+2,2*y:2*y+2]+=-0.5*(I2-G[mu])*ph
                DW[2*y:2*y+2,2*x:2*x+2]+=-0.5*(I2+G[mu])*np.conj(ph)
    g5=np.kron(np.eye(n),s3); H=g5@(DW-np.eye(2*n))
    e,V=np.linalg.eigh(H); gap=np.abs(e).min()
    S=(V*np.sign(e))@V.conj().T
    D=0.5*(np.eye(2*n)+g5@S)
    return D,gap,V,e
def spec(D):
    sv=np.linalg.svd(D,compute_uv=False); return np.sort(sv)
def logp(sv,tol=1e-9):
    nz=sv[sv>tol]; return 0.5*np.log(nz).sum(), int((sv<=tol).sum())
def locgreen(D,sites,tol=1e-9):
    # sum_{x in sites} tr |D|^{-1}(x,x)
    U,sv,Vh=np.linalg.svd(D); # |D| = Vh^* diag(sv) Vh
    inv=np.where(sv>tol,1/sv,0.)
    W=np.abs(Vh.conj().T)**2  # columns: right singular vectors
    rows=np.concatenate([[2*x,2*x+1] for x in sites])
    return (W[rows,:]*inv[None,:]).sum()
N=int(sys.argv[1]); s=int(sys.argv[2]) if len(sys.argv)>2 else 8; w=1.0
c=(N//4,N//2)                 # box centre
cases={}
bA=(c[0]+s//2+3,c[1])         # A_ext just right of the box
aI=((bA[0]+N//2)%N,c[1])      # I_ext at distance N/2 from A_ext
cfar=((c[0]+N//2)%N,(c[1]+N//2)%N)
cases['pair_near']=(torus_field(N,[(aI,1),(bA,-1)],w),c)
cases['vac']=(np.zeros(2*N*N),c)
cases['pair_far_box']=(torus_field(N,[(aI,1),(bA,-1)],w),cfar)
for name,(a1,cc) in cases.items():
    da,M,res=box_da(N,cc,s,w)
    Dp,gp,_,_=overlap(N,a1); D,g,_,_=overlap(N,a1+da)
    svp=spec(Dp); sv=spec(D)
    lp,zp=logp(svp); l,z=logp(sv)
    thp=plaq_angles(N,a1); th=plaq_angles(N,a1+da)
    P,links=box_sets(N,cc,s)
    sites=sorted(set([l_%(N*N) for l_ in links]+[ (l_%(N*N)+ (1 if l_<N*N else N))%(N*N) for l_ in links]))
    Gp=locgreen(Dp,sites)
    print(f"N={N} s={s} {name:13s} M={M} res={res:.1e} Q'={thp.sum()/(2*np.pi):+.3f} Q={th.sum()/(2*np.pi):+.3f} max|th|={np.abs(th).max():.3f} "
          f"gap(H')={gp:.3f} gap(H)={g:.3f} zeros(U')={zp} zeros(U)={z} smin(U')={svp[0]:.3e} s2(U')={svp[1]:.3e} smin_pos(U)={sv[sv>1e-9][0]:.3e} "
          f"logX={l-lp:+.4f} G1_S(U')={Gp:.2f}",flush=True)
print(f"[t={time.time()-t0:.1f}s]")
