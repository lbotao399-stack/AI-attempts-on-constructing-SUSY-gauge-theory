# Independent finite free toron offset computation and factor audit
Research-only. Cross-check overlap_np_fixed_volume_toron_local_KS_dec26.md and prior frozen-harmonic Gaussian Wick series (overlap_np_literal_overlap_KJ_rank_collapse_dec26.md). Exact finite sums evaluated double precision; no interacting continuum or physical current claim.
 
## Independent sign and factor
Actual raw K, S rows from prior deterministic code: A=(0,1,i,−i,1,0) in plane order 12,13,14,23,24,34 and B=(0,1,−i,i,1,0), S row includes factor 2. Both are in same anti-self-dual 3-space (star13=−24, star14=23), bilinear A·B=4. At regular near-central commuting toron h_μ=r α_μ n, charged k=0 nonzero-mode curvature covariance tends C(a)/V per real transverse colour, a_μ=α_μ/N_μ and C(a)=a∧ι_a/|a|². SO4 compression to either dual half gives I/2 by rotate a→e4, so A C(a) B^T=2 independent of a. Two real charged colours and S factor2 yield 8/V. No complex conjugation of S row; this matches direct K0^T J0 matrix only entry (0,3)=8. Agent's actual log-region matched proof demonstrates conditional hard/gauge Gaussian factorization and source dominance using polynomial Pf minors; I independently checked this covariance/compression and sign, not the entire previously established log-prefactor theorem. 
Alternative check for homogeneous quartic core: S_h=(V/2)Σ|h_μ×h_ν|² in 12 variables. Under radial cutoff, if Z1(R)~C log R then Z_t(R)=t^-3 Z1(t^(1/4)R) gives limiting Laplace transform (1+s)^-3, uniform exponential moment near s=0, E S_h→3. O4×SO3 gives average δpqδab/(3V), so again K^T J yields 8/V. This check doesn't prove full measure matching by itself.
 
Free AP p=(2k+1)π/N, B=3−Σcos p, ω=√(B²+Σsin²p), D=(I+(B+iγ·sin p)/ω)/2. Centered P=−(D^-1−I)Ci=i γ·sin p Ci/(ω+B). Actual γ3 Ci row03=i, γ4 Ci row03=−1. At x−y=−r e4, spatial odd term cancels, imaginary temporal term cancels by AP inversion, real P03=−Σ sin p4 sin(r p4)/(V(ω+B)). Independent matrix inverse vs sine-symbol maximum error9.42e−16 over N4,6,8. Exact strict negative r1; other r tested also negative, not asserted for arbitrary r.
 
## Numerical table
Columns δ=8P03/V, full leading=W0+δ, relative δ/W0, and frozen-harmonic order-g² C2. Extra r1 at N6/8 tree-only calculated by same free curvature Fourier formula, no C2 run.
 
|N|r|P03|δ|W0 toron deleted|full leading W0+δ|δ/W0|r^7 δ|frozen C2|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|4|1|-0.09940488318|-0.003106402599|-0.04659603899|-0.04970244159|6.6667%|-0.0031064026|0.002597849063|
|4|2|-0.03800422930|-0.001187632166|0.01282642739|0.01163879522|-9.2593%|-0.15201692|-0.005324667414|
|6|1|-0.09801347437|-0.0006050214467|-0.05313750449|-0.05374252594|1.1386%|-0.00060502145|not run|
|6|2|-0.02321052135|-0.0001432748232|0.003622623750|0.003479348927|-3.9550%|-0.018339177|-0.001501958153|
|6|3|-0.01237041401|-0.00007636058030|0.0007096499204|0.0006332893401|-10.7603%|-0.16700059|-0.0004019981352|
|8|1|-0.09793709002|-0.0001912833790|-0.05393103372|-0.05412231710|0.3547%|-0.00019128338|not run|
|8|2|-0.02205905582|-0.00004308409339|0.003194438988|0.003151354895|-1.3487%|-0.0055147640|-0.001243634176|
|8|3|-0.007632244933|-0.00001490672839|0.0002132373114|0.0001983305830|-6.9907%|-0.032601015|-0.0001088095897|
|8|4|-0.004890990999|-0.000009552716794|0.00006038646602|0.00005083374922|-15.8193%|-0.15651171|-0.00003975618390|
 
The shift is a new O(g^0) term of the actual finite positive-regulator weak-coupling leading expectation under logarithmic toron sectors (fixed N). It is not the g² coefficient C2 from the toron-deleted formal expansion. One cannot repair this by appending δ/g² to C2. At fixed r, δ decays as N^-4 times bounded P03; r^7 δ scales roughly r^4/V if r below period and free P~r^-3. Fixed fraction r/N retains appreciable correction. A full weak expansion may involve 1/logβ terms from log-region matching, so coefficient comparison requires separate asymptotic analysis. No continuum equality, joint limit, physical Ward current or NP coefficient claimed.
 
## Reproducible P03 and arithmetic
```python

import numpy as np,itertools
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e4=np.eye(4);G=[np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]
eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]]);ch4=np.diag([1,1,-1,-1])
tree={(6,1):-.053137504489907325,(8,1):-.05393103371872685,(4,1):-.046596038990994265,(4,2):.012826427388780651,(6,2):.0036226237502305,(6,3):.0007096499204478611,(8,2):.0031944389880781236,(8,3):.00021323731142282537,(8,4):.000060386466017293345}
c2={(4,1):.0025978490630716618,(4,2):-.005324667413960973,(6,2):-.0015019581526799185,(6,3):-.00040199813516816397,(8,2):-.0012436341758622306,(8,3):-.00010880958967983302,(8,4):-.000039756183899705316}
for n in [4,6,8]:
 shape=(n,)*4;V=n**4;coords=np.array(list(itertools.product(range(n),repeat=4)));ap=(2*coords+1)*np.pi/n
 H=ch4@((3-np.sum(np.cos(ap),axis=-1))[:,None,None]*e4+1j*sum(np.sin(ap[:,m])[:,None,None]*G[m]for m in range(4)))
 omega=np.sqrt((3-np.sum(np.cos(ap),axis=-1))**2+np.sum(np.sin(ap)**2,axis=-1))
 D=(e4+ch4@H/omega[:,None,None])/2;Di=np.linalg.inv(D);P=-(Di-e4)@Ci
 # independent spin symbol: D^-1-I = -i gamma.s/(omega+B)
 B=3-np.sum(np.cos(ap),axis=-1)
 Pc=1j*sum(np.sin(ap[:,m])[:,None,None]*G[m]for m in range(4))/(omega+B)[:,None,None]@Ci
 print("N",n,"symbol identity maxerr",np.max(abs(P-Pc)))
 for r in range(1,n//2+1):
  phase=np.exp(-1j*ap[:,3]*r)
  block=np.einsum('p,pij->ij',phase,P)/V
  scalar=-np.sum(np.sin(ap[:,3])*np.sin(ap[:,3]*r)/(omega+B))/V
  # G4 Ci row0 col3 = -1, therefore P03=−i sin p4/(omega+B); Fourier real = −sin p4 sin(rp4)/(omega+B)
  assert abs(block[0,3]-scalar)<1e-12
  delta=8*block[0,3]/V
  w0=tree.get((n,r));cv=c2.get((n,r))
  print(f"N={n} r={r} P03={block[0,3]:.16g} soft={delta:.16g} W0={w0} full={(w0+delta.real)if w0 is not None else None} delta/W0={(delta.real/w0)if w0 is not None else None} C2={cv} ratio={(delta.real/cv)if cv is not None else None}")

```
