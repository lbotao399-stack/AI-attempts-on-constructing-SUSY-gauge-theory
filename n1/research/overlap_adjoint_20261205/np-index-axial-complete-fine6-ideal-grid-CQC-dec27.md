# Complete coarse momentum sum in the small fine6 ideal ν→axial tensor

OpenAI GPT-6 /root/945_scope_review, Dec 27 2026. Research-only. Earlier selected-p block np-index-axial-complete-selected-p-block-CQC-dec27.md; exact mixed tensor np-index-axial-projected-finite-tensor-dec27.md and covariance/alias implementation np-index-axial-one-step-alias-implementation-dec27.md. This extends the previous one-p result to **all coarse momenta of one complete small ideal grid**, not a native physical Schwinger/Mark result. L=3,J=6,m=5,κ=1, Nc=2, fine Nf=6 each axis, trivial gauge background, analytic derivative in profile direction e2, exact AP spin internal loop 6⁴. Formal external p_spin=0 is the local lifted polynomial reader, not a global AP momentum. This period/ratio is well below native guarded assumptions; do not infer a stationary BZ limit, physical r_N, or an anomaly coefficient from this number.

## 1. Analytic q profile derivative on every fine gauge momentum
Use literal Wilson sign Hessian and analytic first profile derivative from complete selected-p memo. Universal gauge Fourier grid n∈{-3,-2,-1,0,1,2}⁴, k=2πn/6. Profile gradient e2 uses i/L derivative at P=0 of q(P)=Σ e^{-iPx}ν_x, and the full color trace −2×−1/2 for one input gauge color. Differentiate spectral projectors, eigenvalues, sign second divided-difference and vertices analytically. Same-link sign-density seagull spin trace is zero for q only, as previously shown. Spin graph seagulls remain.

There are 80 reps: fix absolute component of n on profile axis e2, sort the three other absolute components; each absolute value is 0..3. At boundaries k_i=±π the midpoint formula is not individually periodic. Use basepoint Q(k) already with phases e^{-i(k_μ−k_ν)/2}. Under a signed coordinate permutation R preserving profile axis up to sign, physical link amplitude transformation to Rk mod 2π is unitary T(k) with row i,col j determined by R_ij=σ_i, entry σ_i times e^{-ik_j} if σ_i=−1, otherwise +1. The negative link becomes base x−e_j. Therefore
 Q_alpha(Rk)=det(R) R_{αα} overline(T(k)) Q_alpha(k) T(k)^T.
This handles the reciprocal wraps at −π exactly, not by assuming midpoint signs periodic. Signed permutation prefactor is density pseudoscalar × profile vector. Direct checks at three nonrepresentative wrapped momenta, all 1296 matrices Hermiticity and gauge gradient: max Hermiticity6.21849e−18, gradient7.35568e−18, direct symmetry2.63949e−18. Finite AP loop exact (floating analytic derivative, no extrapolation).

## 2. Self-conjugate p and correct factor
Every coarse bit momentum p=π b, b∈{0,1}⁴, is self-conjugate. For each p let fine plus aliases k_l=(p+2πl)/L and minus labels −k_l. The physical real Fourier field imposes conjugacy between the two aliases (within the same p block). To evaluate the **mixed** Hessian B_{+,-}, temporarily treat the plus and minus wave parameters as two independent formal variables with unwrapped external intermediate fibers +p and −p. Each term in their mixed derivative contains exactly one plus and one minus insertion; each intermediate block is the appropriate alias representation even if the two coarse physical momenta coincide modulo 2π. Thus the prior doubled-fiber Hessian algorithm computes exactly 2 B(v,vbar) (same scale as earlier nonselfinverse pair). It is not the full real-field directional second derivative when p self-conjugate, because the ++ and -- directions can also return to the same coarse momentum; those are not the +,- paired source Hessian entry. Work with the actual Hessian tensor and its Fourier pairing rather than double-counting real perturbations.

For full real Gaussian covariance the connected coefficient is ½Tr(B C Q C) over all oriented p blocks. A nonselfinverse p,-p pair contributes Σ B_{+,-}M because the two orientations are distinct and equal. A selfinverse p appears only once and contributes **half** that sum. With M=C Q^T C and positive-eigenpair symmetry, the existing directional formula computes Σ B M = Σ_{λ>0} λ Y''_mixed(v); the selfinverse result is this divided by 2V_f. The volume V_f=6⁴; q profile sum cancels its own two Fourier amplitude factors, spin Y2 supplies 1/V_f. Raw axial projection unhalved, h² and two charged output color channels as in earlier memo; multiply per input color by3.

Independent direct factor check: p=πe1, actual real conjugate helical alias vector (e3+i e4 principal and conjugate opposite fine wave). Use actual *two physical spin fibers* (central and πe1), exact spectral projection of H0+εH1+ε²H2/2 and exact occupied inverse with literal path S jets. Its whole physical directional central Hessian approaches the formal duplicated mixed Hessian divided by2. Expected axial/h² 4.330127018922193 and mixed value8.660254037844386. Direct FD relative errors at ε=.005,.0025,.00125: 4.10944e−4,1.02715e−4,2.56776e−5 (quadratic). This independently tests self-conjugate half factor, not only symbolic counting.

## 3. Exact coarse orbit reduction
The geometry, covariance after quotient/root-fixed gauge equivalence, literal spin and q paths, and centered source test are equivariant under signed coordinate transformations R fixing e2. q's profile derivative is pseudoscalar × profile vector; axial graph read is axial vector, so their contracted product transforms as a scalar under this subgroup. In particular at π edges retain the basepoint reversal phase −exp(−ik_i). For arbitrary p with a component π, raw quotient covariance may not transform identically if the distinguished principal-gradient representative changes alias; this is not a physical symmetry failure. The tree/quotient congruence proves equivalence on root-invariant tensors. In computation choose a reflected non-profile axis with p_i=0 when possible; otherwise verify actual M anticommutes with reflection or explicitly sum both signs. All eight chosen reps did satisfy the exact numerical sign-pair test after this choice.

At Nc=2 every p component 0 orπ; rotations/permutations of the three non-profile axes preserve only the count of their π components. The eight reps are bα=0/1 and number of π among 3 other axes n=0,1,2,3. Multiplicity binomial(3,n) is exact, sums to16. Each p selfinverse separately carries the half weight, including p=0. At harmonic p=0 use exact principal L²/κ covariance and nonprincipal transverse bare inverse; the literal q profile Hessian kills the principal zero gauge wave to roundoff. Do not omit this p block.

## 4. Full grid numerical result
Complete signed eigenfactor contraction in each orbit (all81 aliases and four link directions; analytic q derivative, analytic occupied Y₂). Per input gauge color raw axial/h²:
- 0000 weight1: −2.5523523420623455e−6 (78 positive eigenpairs).
- 1000 weight3: −1.9336127792398682e−5 (54).
- 1010 weight3: −5.830644468801996e−6 (36).
- 1011 weight1: −2.893026934405745e−6 (24).
- 0100 weight1: −1.001405023646084e−6 (78).
- 1100 weight3: −3.445398776488978e−6 (54).
- 1110 weight3: −2.1953309232194802e−6 (36).
- 1111 weight1: −1.4711384272647058e−6 (24).
Sum all 16 coarse momenta: per color −0.00010034042861010627−1.65241e−22 i; all three gauge colors
  **−0.00030102128583031884 −4.95724e−22 i**
in the raw unhalved axial/h² units, coefficient of normalized grade g_phys² of the positive linear profile ν/g_phys² source. The absolute sum over all orbit blocks equals the signed magnitude. All 384 explicitly evaluated positive eigenpair terms in the eight representatives were strictly negative, and all negative partners reflect to same signed contribution. No observed cancellation in any block or among momenta. Full tree/quotient covariance congruences ≤9.55e−13 Frobenius, q gradient invariance ≤1.48e−16, M congruences ≤8.75e−16; sampled graph tree/reflection checks in each orbit agree at floating roundoff. Full sign result is a small ideal numerical calculation with exact analytic derivative, not an interval sign theorem for arbitrary lattice volume. Physical source placement/kinetic normalization, actual masks and nonlinear Marked transport, and large ratio/period/stationary shell limit remain separate. A negative full Nc2 diagnostic is not evidence of an NP correction differing from one loop by itself.

## 5. Reproducibility
Local scratch directory the local calculation directory; no repository writes. Scripts:
- check_q_profile_fine6_analytic_dec27.py SHA256 15c53b216a899db41c37877bec720aadb5497803e44b1a61ea764d20588eae53.
- check_fine6_CQC_orbit_dec27.py final SHA256 f2f76679640df2441c559c2ab9a168ab2a26913e00fe98a016f2c1ebff2f73e1, PKEY=comma-separated bits; uses exact root quotient and same reflected axis if available, otherwise explicitly sums both eigenvalue signs. The first successful p0000/1000/1011/0100 runs used the same mathematical code before adding the adaptive reflection-axis choice, which does not alter those evaluated contractions. The p=0 removable band value fix is included. 
- check_selfconjugate_factor_dec27.py SHA256 8c967bf9d625bb65e4ccccd1b8da2ac612b2f291cbae1701fabceb89c78.
- Literal gamma/sign helper check_overlap_q_hessian.py SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22.
Saved matrix q_profile_fine6_analytic_dec27.npz SHA256 8f92c5c1509fafaf084a1540c2d11673a55b3a620633cd9d811f751298533bad.
All eight orbit arrays and SHA256:
0000 e412057b60c4ae8193091219823adc749d250527d363b4fd9e6ea5c0160606e7
0100 81fd1ba728ee5d3757287f67452634ac592c9b29acd50a66184a1b177f77346c
1000 4149896b01138ad1ff70ce4d83f9d0bacc3f99e2a54b90d2eaf7f214d5cd0738
1010 ce7e12d103db7cefe791e6d16b289509f8a64d3d12f077cdd6252bbe42ac3ddb
1011 aa9396c4e7517fa15c7b52a3ce367f78b6b064db720e88717af5825b1d050167
1100 da7b3e963b51e295c168d4d681b376690d5054afeeb4fc0284c153e54ca52408
1110 8deb0f63c72bd16c6c40be2f31cd4afe8563cc17e3df2e3263eac5ec64a722da
1111 4abbfa74e172e1dae4063da6b8a1083e7da126a9b97b5175b3818ba5455cdfbb
Run OPENBLAS_NUM_THREADS=1. Exact final hash manifest and two direct nonrepresentative p orbit checks follow below.
Independent nonrepresentative momentum orbit checks both PASS exit0 using the final script. p0010 (rotation of 1000) per-color −1.933612779239867e−05, agrees with representative to 1.3e−20; p0110 (rotation of 1100) per-color −3.445398776488977e−06, agrees to 8.5e−22. Their complete saved arrays SHA256 24c77b9ba69da547bb07b24e5c694ddf152dbf76bde751ac126f41cd05e3c382 and dfaea4d36e75a1b7329303be8e9ebfc7d1f8cd0b09b47b009e93c35d7c9e6ca7 respectively. This independently checks full projected numerical orbit multiplicity, not just raw q symmetry. All eight reps finished successfully; all raw reflection pairing checks ultimately satisfied with appropriate axis (largest raw relative residual 5.96e−14), discarded null eigen abs sums below1.8e−16. The full-grid total above is the complete sum over ideal Nc2 coarse grid and all aliases; native stationary/continuum sign and physical coefficient still open.

Executable repository copies relocate only the default helper lookup to the script directory; original receipt SHA256 values precede that path relocation.
