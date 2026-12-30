# coercivity test: per-mode covariant gradient energy <psi,-Delta_U psi> vs <psi,D^*D psi> on low modes,
# and the canonical-path block Poincare bound ||(1-P)psi||^2 <= 2 d l^2 ||grad psi||^2 + 2 sum_y h(y)|psi(y)|^2.
import sys, numpy as np, warnings; warnings.filterwarnings('ignore')
sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2],sys.argv[3]]+sys.argv[4:]
import toy2d_u1 as T
N=int(sys.argv[1]); l=int(sys.argv[2]); T.rng=np.random.default_rng(int(sys.argv[3])); T.N=N; T.l=l
def grad_energy(Pi,Us,n):
    V=n*n; P=Pi.reshape(n,n,2,-1); E=0.0
    for mu in range(2):
        sh=np.roll(P,-1,axis=mu); g=Us[mu][:,:,None,None]*sh-P; E+=np.sum(np.abs(g)**2,axis=(0,1,2))
    return E
def hol_weight(Us,n,l):  # h(y)=l^-2 sum_x |1-hol(L_xy)|^2, L_xy: y -(coord path: dir0 then dir1)-> x -(tree)-> root -(tree)-> y
    h=np.zeros((n,n))
    def tr(r0,r1,k0,k1):  # tree transport root<-x as in blockQ
        T_=1+0j
        for a in range(k0): T_*=Us[0][r0+a,r1]
        for b in range(k1): T_*=Us[1][r0+k0,r1+b]
        return T_
    for X0 in range(n//l):
        for X1 in range(n//l):
            r0,r1=l*X0,l*X1
            for y0 in range(l):
                for y1 in range(l):
                    acc=0.0; Ty=tr(r0,r1,y0,y1)
                    for x0 in range(l):
                        for x1 in range(l):
                            # transport x<-y along path y->(x0,y1)->(x0,x1): as phase of hopping U(z)psi(z+mu)
                            G=1+0j; z0,z1=y0,y1
                            while z0!=x0:
                                if x0>z0: G*=np.conj(Us[0][r0+z0,r1+z1]); z0+=1
                                else: z0-=1; G*=Us[0][r0+z0,r1+z1]
                            while z1!=x1:
                                if x1>z1: G*=np.conj(Us[1][r0+z0,r1+z1]); z1+=1
                                else: z1-=1; G*=Us[1][r0+z0,r1+z1]
                            # T_{x<-r<-y} = conj(tr(x)) * tr(y);  G = transport y->x  (psi(x) ~ G psi(y))
                            Txry=np.conj(tr(r0,r1,x0,x1))*Ty
                            acc+=abs(G-Txry)**2
                    h[r0+y0,r1+y1]=acc/l**2
    return h
for model,sig in [('free',0),('perim',0.1),('perim',0.2),('area',0.1),('area',0.2)]:
    U=T.field(model,sig,N); Us=T.seam(U,N); D,_=T.overlap(Us,N)
    v,Psi=np.linalg.eigh(0.5*(D+D.conj().T)); del D
    Q=T.blockQ(Us,N,l); h=hol_weight(Us,N,l)
    print(f"## {model} sig={sig} N={N} l={l} <h>={h.mean():.4f}")
    print("  t      k   <-Lap>/k  <D*D>/k  ratio   S1/k   PoincareRHS/k  (2*d*l^2*grad + 2*sum h|psi|^2)/k  hol-part/k")
    for t in [0.05,0.07,0.1,0.13,0.17]:
        sel=np.sqrt(v)<=t; k=int(sel.sum())
        if k==0: continue
        Pi=Psi[:,sel]; Eg=grad_energy(Pi,Us,N).sum(); Ed=v[sel].sum()
        R=Pi-Q.conj().T@(Q@Pi); S1=float(np.real(np.vdot(R,R)))
        dens=(np.abs(Pi.reshape(N,N,2,-1))**2).sum(axis=(2,3))
        hp=2*np.sum(h*dens); rhs=2*2*l*l*Eg+hp
        print(f"  {t:.2f} {k:4d}  {Eg/k:.5f}  {Ed/k:.5f}  {Eg/max(Ed,1e-12):6.2f}  {S1/k:.4f}  {rhs/k:.4f}  {hp/k:.4f}")
