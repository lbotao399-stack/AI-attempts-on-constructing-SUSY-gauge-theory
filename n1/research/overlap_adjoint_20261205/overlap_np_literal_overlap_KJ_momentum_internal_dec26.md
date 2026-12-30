# Finite geometric comparisons and momentum acceleration for internal overlap P2
December 26, research-only. Same harmonic-free transverse gauge perturbation convention and bare K–S source, not physical continuum or NP matching.
 
General Wick code in overlap_np_literal_overlap_KJ_general_Wick_dec26.md evaluated 2³×6 y=2e4: tree .0048067687914659755, full C2 effective beta −.0020367183912053805, bare-beta collar slope −.0024033843957329878 κ. Same separation 2³×4 gave tree .01563209896201679, C2 −.005428997938123058. The separation-power rescaled C2 (canonical dimension 7 mixed correlator, r=2) changes from −.6949117360797514 to −.2606999540742887. These are not evidence of continuum convergence; changing period at fixed separation tests finite geometry, and tree contamination remains.
 
## Internal P2 acceleration
Gauge Fourier k=2π n/L, AP spin p=(2n+1)π/L. H0(p)=Γ5[(3−Σ cos p)I+iΣγ sin p] eigensystem spin4×4. Gauge Γ(k)=(I−ww†/|w|²)/|w|², wμ=1−e^{ikμ}, k≠0. Choose eigensystem of Γ(k), weighted vector a=√(eigenvalue/V) polarization. H1 spin-only (colour ad generator stripped) from p to p+k:
h=Σ aμ Γ5[(γμ−I)e^{ipμ}+(γμ+I)e^{-i(p+k)μ}]/2.
It is *anti-Hermitian* for real gauge field, because the removed adjoint generator is also anti-Hermitian; reverse conjugate mode h_v=−h_u† and s_v=−s_u†. Same-link mixed ordered H2 at p is Σ |aμ|² Γ5[(γμ−I)e^{ipμ}+(−γμ−I)e^{-ipμ}]/4. Now use same-sign and opposite-sign divided-difference second sign derivative at p, with product over the single intermediate momentum p+k. D1/2 similarly. Inverse formula p2ordered(p)=(I_p D2 I_p−I_p D1_v I_{p+k} D1_u I_p) C^-1. Sum k and up to three polarizations, Fourier back with e^{ip(x−y)}/V and colour factor −2. Costs O(V²) arithmetic, O(V) work memory after free momentum eigensystem. Dense method uses O(V⁴) matmul cost across ~3V real modes. This does not yet accelerate other components; dense P1link O(V⁴), dense gauge matrices O(V²) memory, external ordered P2 O(V³) per fixed pair. 
Independent checks on 2³×4: H0 block 1.33e−15; H1 mode difference 1.21e−16; Γ reconstructed to 1.80e−16; final internal P2 block to dense 8.03e−18 and Wick internal coefficient −.0023824298776452205. Code:
```python

def momentumInternal():
 coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims
 ap=kp+np.pi/dims
 hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
 evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2
 Ip=np.linalg.inv(Dp);out=np.zeros((V,4,4),complex)
 for ik,k in enumerate(kp):
  w=1-np.exp(1j*k);lam=np.vdot(w,w).real
  if lam<1e-10:continue
  gam=(e4-np.outer(w,w.conj())/lam)/lam
  le,ve=np.linalg.eigh(gam)
  shift=np.array([ix[tuple((coords[p0]+coords[ik])%dims)]for p0 in range(V)])
  for b in range(4):
   if le[b]<1e-10:continue
   a=ve[:,b]*np.sqrt(le[b]/V)
   # H_u from p -> p+k. H_v from p+k -> p; Hermitian for real A, conjugate modes
   h=np.array([sum(a[m]*ch4@((G[m]-e4)*np.exp(1j*ap[p0,m])+(G[m]+e4)*np.exp(-1j*(ap[p0,m]+k[m])))/2 for m in range(4)) for p0 in range(V)])
   he=Up[shift].conj().transpose(0,2,1)@h@Up
   hve=-he.conj().transpose(0,2,1)
   gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];off=sd!=0
   su=np.zeros_like(he);su[off]=sd[off]*he[off]/gap[off];sv=-su.conj().transpose(0,2,1)
   h2=np.array([sum((abs(a[m])**2/2)*ch4@((G[m]-e4)*np.exp(1j*ap[p0,m])+(-G[m]-e4)*np.exp(-1j*ap[p0,m]))/2 for m in range(4)) for p0 in range(V)])
   h2e=Up.conj().transpose(0,2,1)@h2@Up
   gap0=evp[:,:,None]-evp[:,None,:];sd0=sp[:,:,None]-sp[:,None,:];off0=sd0!=0
   s2=np.zeros_like(h2e);s2[~off0]=-(sv@su)[~off0]/(sp[:,:,None]+sp[:,None,:])[~off0]
   # ordered v then u: H_v S_u−S_v H_u
   s2[off0]=(sd0*h2e-(hve@su-sv@he))[off0]/gap0[off0]
   du=ch4@Up[shift]@su@Up.conj().transpose(0,2,1)/2
   dv=ch4@Up@sv@Up[shift].conj().transpose(0,2,1)/2
   d2=ch4@Up@s2@Up.conj().transpose(0,2,1)/2
   out+=((Ip@d2@Ip-Ip@dv@Ip[shift]@du@Ip)@Ci)
 # Fourier x-y
 pp=-2*np.einsum('p,pij->ij',np.exp(1j*ap@(np.array(x)-np.array(y)))/V,out)
 return pp
mp=momentumInternal()
print("momentum internal P2 block error",np.max(abs(mp-p2avg)))
print("momentum exact internal Wick",3*np.sum((LX@cov@LY.T)*(K0@mp@J0.T)))

```

## P1 single-link derivative FFT acceleration
For p=q+k, hμ(p,q)=Γ5[(γμ−I)e^{iqμ}+(γμ+I)e^{-ipμ}]/2. The link at z contributes e^{-ikz}/V; Fourier transform x,y gives e^{ipx−iqy}/V. Sum q in fixed k using divided-difference and free inverse, then FFT over all four axes to evaluate every site z and link μ simultaneously. O(V²) operations and O(V) memory; dense reference error 4.61e−17. Code:
```python

def momentumP1link():
 coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims
 hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
 evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2;Ip=np.linalg.inv(Dp)
 coeff=np.zeros((V,4,4,4),complex)
 for ik,k in enumerate(kp):
  shift=np.array([ix[tuple((coords[p0]+coords[ik])%dims)]for p0 in range(V)])
  gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];off=sd!=0;divk=np.zeros_like(gap);divk[off]=sd[off]/gap[off]
  for m in range(4):
   h=ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2
   he=Up[shift].conj().transpose(0,2,1)@h@Up
   dp=ch4@Up[shift]@(divk*he)@Up.conj().transpose(0,2,1)/2
   pp=Ip[shift]@dp@Ip@Ci
   phase=np.exp(1j*(ap+k)@np.array(x)-1j*ap@np.array(y))/V**2
   coeff[ik,m]=np.einsum('p,pij->ij',phase,pp)
 return np.fft.fftn(coeff.reshape(*shape,4,4,4),axes=(0,1,2,3)).reshape(4*V,4,4)
mp1=momentumP1link()
print("P1link FFT momentum error",np.max(abs(mp1-P1link)))

```

## Fourth geometry
3³×4, y=2e4, full original dense general Wick algorithm (V=108, spin/color1296). Tree +.013518787040241061; C2=−.005038606905098921 effective beta (imaginary −1.94e−19), bare-beta collar slope −.006759393520120531 κ. F1P0F1 −.0005218743164851493, F1P1F0 and reverse +.0003884976746845404, external P2 −.000036582831483358636, F2P0F0 and reverse −.002078109476555811, internal P2 −.0032033066432019175; −W1 end S1 −.00023894168107211754, −W1 source S1 +.0002379291760272331. Normalization Wilson +.00219554, Haar −.00040443, FP −.00023488, Pf +.00011354, S1² +.00043363. Rescaled r⁷ C2=−.6449416838526619. Same temporal period 4 but larger spatial lengths relatively close to former 2³×4; changing temporal period to6 gives substantial finite-period effects. This is a small-volume finite diagnostic, not continuum or NP computation. All directional checks retained, worst quoted F1F1 reconstruction ~2.18e−17, P2 ordered color 5.97e−21, sparse S1 derivative 1.43e−15.
