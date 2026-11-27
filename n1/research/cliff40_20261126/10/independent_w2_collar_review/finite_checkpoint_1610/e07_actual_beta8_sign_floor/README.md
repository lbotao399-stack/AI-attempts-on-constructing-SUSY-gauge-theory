# Explicit β8 signed BB lower at finite hopping, including m near zero

Original finite N_s=N_t=6 AP Wilson–Majorana with real original β=8, exact full original spatial weights, 0.2<=a<=0.3 with a=2κ=1/(4+m). This covers all narrow signed/ABS decks discussed earlier. Cγ0 BB sign/positive Hilbert–Schmidt identity is as in e07_midpoint_positive (manifest 7b9a025be02001d883e15b1d8ec1cf71b68185dfb2a7e667fb0622c926ccc492); use square-root-free test formula of e07_thick_transfer and the original positive transfer construction dca73e7869c364b5a1a712f1da1ce65a6974ef6a. The bound is astronomically small, not an estimate, and does NOT beat the signed-to-ABS difference floor or prove D4 positivity. Separate from the low hopping Taylor regime.

Use K=Khat normalized by its one-link vacuum factors, so 0<=K<=1, K vacuum vacuum, K f=q1^4 f, q1>4/5 (e07_beta8_character_bridge). V=vF is positive gauge-equivariant multiplication. Let B_k be original zero-momentum magnetic lower (coherent annihilator) spin row with gauge-dependent coefficient f: ||f||²=486 and ||f(U)||<=256; u0 is constant singlet Fock vacuum. The marked W=vF[B_k] = c(f) V/sqrt(a). In particular W†u0=V f/sqrt(a), without scalar coherent approximation. Define D=10^4000000, a real envelope, not the Dirac operator. Uniform D^-1<=V<=D and ||W||<=D² follow as below.

## Positive source test by regularizing one range approximation
Set R=K V K V K on the exact physical Hilbert space. For x, Cauchy with K^(1/2)x in <K^(1/2)x,K^(1/2) V Kx> gives
  <x,Rx> >= D^-2 ||Kx||^4/<x,Kx> >= D^-2 ||Kx||³/||x||,
with the zero case by continuity. Also ||R||<=D². Let x=P_R([0,eps])u0. Spectral projection yields <x,Rx><=eps||x||². Since K u0=u0, ||x||²=<u0,x>=<u0,Kx><=||Kx||; hence ||P_R([0,eps])u0|| <= (eps D²)^(1/3). This is the quantitative control missing from naive dense range inversion.

Take eps=D^-17, M=D^22 (integer), and
  u = D^-2 sum_{j=0}^{M-1} (I−R/D²)^j u0.
Then ||u||<=D^20, the residual r=u0−R u is (I−R/D²)^M u0, and by splitting the spectrum ||r||<=D^-5+exp(−D³)<D^-4. Also ||R u||<=1 since its spectral multiplier lies in [0,1]. This is a proof test vector, not an iteration budget recommendation.

Let z=W† R u. Then ||z||<=D², and <f,W†u0>=<f,V f>/sqrt(a)>=486/D. Numerical error in replacing u0 by R u is at most sqrt(486)D²D^-4. Hence |<f,z>|>=243/D. Projecting on the exact K eigenprobe gives ||K z||>=q1^4·243/(sqrt(486)D)>1/D, even when other characters interfere. For w=R z, the same R inequality yields ||w||>=D^-2 ||Kz||³/||z||²>=D^-9. Set the second variational test vector equal to w. Then L=<u,R W R w>=||w||², so there is no sign cancellation or need to resolve a near-zero individual matrix element by empirical subtraction.

## BB lower and coefficient bounds
The exact lower harness with the same physical Z and K now gives
  BB_signed >= a |L|²/(216 Z <u,Ru> <w,Rw>)
            >= a ||w||²/(216 Z D² <u,Ru>)
            >= D^-69 / 1080,
because <u,Ru><=D^42 and Z<=D^7. For Z, Tr K = 2^q λ0^-648, q=1296, λ0>=e^-16, hence Tr K<D. T=M_g K M_g obeys ||T||<=D, Tr T<=D Tr K (physical trace bounded from full). Thus Z=Tr_phys T^6<=D^7. K normalization cancels exactly from the lower harness and does not change the underlying signed expectation.

Uniform V floor: 0.1I<=B<=1.9I, det B in [0.1^q,1.9^q], and eigenvalues of aB^-1 at least 1/10 and at most 3. Therefore Γ eigenvalues lie in [10^-q,3^q]. E=exp[−c^T A c/(2a)] and its inverse have norm <=e^(1.5 q²), from ||A||<=3a and CAR. For F=E det B Γ(a B^-1) E†, v>=e^-10368. Thus λmin(V)>=e^(−10368−3q²) 10^(−2q)>D^-1 and λmax(V)<=e^(3q²)6^q<D. Since CAR gives ||c(f)||<=256 and a>=1/5, ||W||<=256 sqrt(5)D<D². All constants are direct at finite a, not analytic continuation from a near zero. D^-69/1080 is ~10^-276000003 and far below the available absolute signless transfer error ~10^-484, so no positive bound for ABS and no useful ratio conditioning is inferred. The proof provides a difference-free finite route; drastic norm improvements would be needed for numerical relevance. No chain, numerical field solve, or Git.
