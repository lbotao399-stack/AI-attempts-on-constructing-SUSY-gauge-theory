# Model: k quartets vanishing at the fibre centre, f_k(z)=|z_1|^{2k} (aligned) or |z|^{2k} (isotropic),
# round fibre (6 coincident staples), pi^w ∝ w(|z|)^6 (sin|z|/|z|)^2 d^3z, w = exact SU(2) bump convolution (as fibre4d.py);
# Wilson factor exp(6 beta cos|z|) (Tr U_p = 2cos|z|).  log Phi = log sup f - log E_pi f.
import numpy as np
def fb(a):
    x=240**2*(2-2*np.cos(a)); out=np.zeros_like(a); m=x<1; out[m]=np.exp(-1/(1-x[m])); return out
amax=2*np.arcsin(1/480)
def wconv(theta):
    a=np.linspace(0,amax,301); c=np.linspace(-1,1,301); A,C=np.meshgrid(a,c,indexing='ij')
    cb=np.clip(np.cos(theta)*np.cos(A)+np.sin(theta)*np.sin(A)*C,-1,1)
    return np.trapezoid(np.trapezoid(fb(A)*np.sin(A)**2*fb(np.arccos(cb)),c,axis=1),a)
R=2*amax; r=np.linspace(0,R,1201)[:-1]+R/2400; w=np.array([wconv(t) for t in r]); w/=w.max()
lw=6*np.log(np.maximum(w,1e-300))+2*np.log(np.sin(r)/r)+2*np.log(r)   # radial measure r^2 dr
print(f"fibre radius R={R:.6f}")
print(" k   logPhi_iso(b=0)  logPhi_aligned(b=0)  sqrt(k)  logPhi_iso(b=1e4) logPhi_iso(b=1e6)")
for k in [1,2,4,8,16,32,64,128,256]:
    res=[]
    for beta,al in [(0,0),(0,1),(1e4,0),(1e6,0)]:
        lp=lw+6*beta*np.cos(r); lp-=lp.max(); p=np.exp(lp); p/=p.sum()
        # E|z|^{2k}, E|z_1|^{2k} = E|z|^{2k} * E_sphere cos^{2k} = E|z|^{2k}/(2k+1)
        lE=np.log(np.sum(p*(r/R)**(2*k)))-(np.log(2*k+1) if al else 0)
        res.append(-lE)  # sup f = R^{2k}
    print(f"{k:4d}  {res[0]:10.3f}  {res[1]:10.3f}  {np.sqrt(k):7.3f}  {res[2]:10.3f}  {res[3]:10.3f}")
# shape factor sigma^w_F = p^w_max R_F^3 for the round fibre (density w.r.t. d^3z); R_F = round-fibre radius
lw0=6*np.log(np.maximum(w,1e-300))+2*np.log(np.sin(r)/r)
Z=np.sum(np.exp(lw0)*4*np.pi*r**2)*(r[1]-r[0]); pmax=np.exp(lw0).max()/Z
print(f"round fibre: R_F={R:.6f}, p^w_max={pmax:.4e}, sigma^w_F=p_max R_F^3={pmax*R**3:.4f}, (4/3)sigma={4/3*pmax*R**3:.4f}; ball-uniform value 3/(4pi)={3/(4*np.pi):.4f}")
