# Intra-block witness: l-periodic A_0 with zero period sums (all lassos and coarse loops trivial, Ua gauge-equivalent to free).
# For the lowest eigenvectors psi of D (hence of Dflat = g(D)), lambda_flat = g(lambda):
#   ||Za psi|| = ||(D(Ua) - lambda_flat) Q psi|| >= dist(lambda_flat, spec D(Ua)) ||Q psi||   (D(Ua) normal).
# usage: python3 vel.py "N1,N2,.." l "A1,A2,.." [pattern: sin|rand] [seed]
import numpy as np, sys, warnings
warnings.filterwarnings('ignore')
exec(open('rzlib.py').read())
NL=[int(a) for a in sys.argv[1].split(',')]; l=int(sys.argv[2]); AL=[float(a) for a in sys.argv[3].split(',')]
pat=sys.argv[4] if len(sys.argv)>4 else 'sin'; seed=int(sys.argv[5]) if len(sys.argv)>5 else 7
print(f"## l={l} pattern={pat} seed={seed}")
print("# N A | i |lam| tau=l|lam_fl| |lam_fl| |lam_free_fl(same i)| | dist(lam_fl,spec Da) ||Q psi||^2 ||Za psi||^2 | ratio |lam_fl|/|lam_free_fl| | ||Za psi||^2/tau^2  ||Za psi||^2/tau^6 | maxeps maxv | rms fine plaq")
for n in NL:
    ref=None
    for A in [0.0]+AL:
        rng=np.random.default_rng(seed)
        Ar=np.arange(l)
        if pat=='sin': th=A*np.sin(2*np.pi*Ar/l+0.3)[:,None]*np.cos(2*np.pi*Ar/l)[None,:]
        else: th=rng.normal(0,A,(l,l)); th-=th.mean(0,keepdims=True)
        a0=np.tile(th,(n//l,n//l)); g=rng.uniform(0,2*np.pi,(n,n))
        U=[np.exp(1j*(g+a0-np.roll(g,-1,0))),np.exp(1j*(g-np.roll(g,-1,1)))]
        Us=seam(U,n); D,_,_,_=overlap(Us,n)
        eres=None
        w,Wv=np.linalg.eigh((D+D.conj().T)/2); Wv=np.ascontiguousarray(Wv[:,:8])   # Re D = D*D (GW-normal): lowest 8, D-invariant
        Ky=Wv.conj().T@(((D-D.conj().T)/2j)@Wv); y,C=np.linalg.eigh((Ky+Ky.conj().T)/2); Wv=Wv@C
        lam=np.array([np.vdot(Wv[:,i],D@Wv[:,i]) for i in range(8)])
        o=np.argsort(np.abs(lam)); lam=lam[o]; Wv=Wv[:,o]
        lamf=l*lam/(1+(l-1)*lam)
        nc=n//l; T=tree(Us,n,l); Q=blockQ(T,n,l); Ub=coarseU(Us,n,l); G=lassos(Us,T,n,l)
        m=[G[mu].mean(2)/Ub[mu] for mu in (0,1)]; Ua=[Ub[mu]*m[mu]/np.abs(m[mu]) for mu in (0,1)]
        eps=max(np.abs(1-m[mu]/np.abs(m[mu])).max() for mu in (0,1)); vb=max((2*(1-np.abs(m[mu]))).max() for mu in (0,1))
        Da,_,_,_=overlap(Ua,nc); la=np.linalg.eigvals(Da)
        if A==0.0: ref=np.abs(lamf[:8]); continue
        rf=np.sqrt(np.mean(np.angle(plaq(U))**2))
        for i in (0,2):
            psi=Wv[:,i]/np.linalg.norm(Wv[:,i]); qp=Q@psi; er=np.linalg.norm(D@psi-lam[i]*psi)
            dist=np.abs(la-lamf[i]).min(); za=np.linalg.norm(Da@qp-lamf[i]*qp)**2; tau=np.abs(lamf[i])
            print(f"{n} {A} | {i} {abs(lam[i]):.5f} {tau:.5f} {ref[i]:.5f} | {dist:.3e} {np.linalg.norm(qp)**2:.4f} {za:.3e} | {tau/ref[i]:.5f} | {za/tau**2:.3e} {za/tau**6:.3e} | {eps:.1e} {vb:.1e} | {rf:.4f} | eigres {er:.1e}",flush=True)
