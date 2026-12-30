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

from scipy.integrate import quad
N=int(sys.argv[1]); s=int(sys.argv[2]); w=1.3
c=(N//4,N//2); bA=(c[0]+s//2+3,c[1])
P,links=box_sets(N,c,s)
Ssites=sorted(set([l_%(N*N) for l_ in links]+[(l_%(N*N)+(1 if l_<N*N else N))%(N*N) for l_ in links]))
n=N*N
PS=np.zeros(2*n); 
for x in Ssites: PS[2*x:2*x+2]=1
def dist_to_S(N):
    d=np.full(n,10**9)
    for x in range(n):
        x1,x2=x%N,x//N
        for y in Ssites:
            y1,y2=y%N,y//N
            dd=min(abs(x1-y1),N-abs(x1-y1))+min(abs(x2-y2),N-abs(x2-y2))
            if dd<d[x]: d[x]=dd
    return d
phi=dist_to_S(N)
da,M,res=box_da(N,c,s,w)
def Qop(e,V):
    # Q_S = (1/pi) int (H-it)^{-1} P_S (H+it)^{-1} dt ; in eigenbasis: (1/pi) int dt /((e_i - it)(e_j+it)) = 2/(|e_i|+|e_j|) if sign equal else 0 ... compute exactly
    A=V.conj().T@(PS[:,None]*V)
    ei=e[:,None]; ej=e[None,:]
    # (1/pi)int dt/((ei-it)(ej+it)) = 2/(ei+ej) if ei,ej>0 ; -2/(ei+ej) if both<0 ; 0 otherwise
    K=np.where(ei*ej>0, 2/np.abs(ei+ej), 0.)
    return V@(K*A)@V.conj().T
for name,a1 in [('vac',np.zeros(2*n)),('pair_near',torus_field(N,[(((bA[0]+N//2)%N,c[1]),1),(bA,-1)],w))]:
    Dp,gp,Vp,ep=overlap(N,a1); D,g,V,e=overlap(N,a1+da)
    gmin=min(gp,g); b=gmin/2; alpha=np.log(1+b/2)   # 2D: b=d(e^a-1), d=2
    J=quad(lambda t: 1/(np.sqrt(gmin**2+t**2)-b)**2,-np.inf,np.inf)[0]
    g5=np.kron(np.eye(n),s3)
    Hd=g5@(overlap.__globals__['np'].eye(2*n))  # dummy
    # Delta = H-H' norm
    Hp=(Vp*ep)@Vp.conj().T; H=(V*e)@V.conj().T; nDel=np.linalg.norm(H-Hp,2)
    QU=Qop(e,V); QUp=Qop(ep,Vp)
    for m in [0.01,0.1,0.5]:
        Dm=(1-m)*D+m*np.eye(2*n); Dpm=(1-m)*Dp+m*np.eye(2*n)
        lhs=0.5*(np.log(np.abs(np.linalg.eigvals(Dm))).sum()-np.log(np.abs(np.linalg.eigvals(Dpm))).sum())
        Uu,sv,Vh=np.linalg.svd(Dpm); Rv=Vh.conj().T   # |Dpm| = Rv diag(sv) Rv^*
        Om=Uu@Vh                                   # D = Om |D|
        Ahalf=(Rv*sv**-0.5)@Rv.conj().T
        Y=(1-m)*Ahalf@Om.conj().T@(Dm-Dpm)/(1-m)@Ahalf if m<1 else None
        sY=np.linalg.svd(Y,compute_uv=False)
        step1=0.5*np.log(1+sY).sum(); tn=0.5*sY.sum()
        Ainv=(Rv/sv)@Rv.conj().T
        TU=np.trace(Ainv@QU).real; TUp=np.trace(Ainv@QUp).real
        step2=(1-m)*nDel/8*(TU+TUp)
        wts=np.exp(-2*alpha*phi); G1=sum(wts[x]*np.trace(Ainv[2*x:2*x+2,2*x:2*x+2]).real for x in range(n))
        step3=(1-m)*nDel*J/(4*np.pi)*G1
        print(f"N={N} {name:9s} m={m:4.2f} |Delta|={nDel:.3f} g={gmin:.3f} alpha={alpha:.4f} J={J:.3f}  logratio={lhs:+.4f} <= Weyl {step1:.4f} <= tr/2 {tn:.4f} <= HS {step2:.4f} <= CT {step3:.2f}  ok={lhs<=step1+1e-9<=tn+2e-9 and tn<=step2+1e-9 and step2<=step3+1e-9}",flush=True)
print(f"[t={time.time()-t0:.1f}s]")
