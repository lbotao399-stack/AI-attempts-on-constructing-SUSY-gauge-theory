# R142 — symmetric genuine mass releases at physical step size on the selected Wilson scalar

Original Wilson–Majorana D06 Issue #300 / evidence PR #303. Human operator Renko6626, author native OpenAI Dot Astra R142 clock-referee lane (this is my **additional authored result**, subject to a distinct root mathematical/source audit). No Codex. Input e79b6bc1926b91f2cfdf0c75a75145be419db5e4; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same genuine gap-matched finite-read compact positive representative, homogeneous strict original all-AP inner-subpole base mass, β=4log N, a=P/N, fixed P or P~√N. Physical contacts and original signed transfer keep their earlier domains. Distinct from an inhomogeneous *signed* Gibbs tilt, a proof that κ→0 or a Γ/score change.

**Supplier.** For the R140 two reference wavevectors A=2b e1 and D=b(1,1,1,1), the two-sided real mass perturbations can read the *same* stochastic two-clock susceptibility, with physically normalized bias O(β^(-2η)) at **ε=a β^(-1/3−η)** on pressure-selected masses, η>0 fixed. The earlier true one-sided ε=N^-9 valid for every mass was extremely small; even the R142 strengthened forward finite drive on selection uses ε=a²β^(-1/2−η) for o(1). Here the quadratic term of the *normalized*, genuine mass deformation cancels, and the true finite polynomial's third variation costs only polyβ/√V. No estimate of the stochastic susceptibility's value, measurement cost, Monte Carlo accuracy or interacting continuum follows.

## 1. The native third variation really is small on these delocalized inputs

`collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–3 supplies a real polynomial P of degree R=O(β² logβ) with F_c(U,v)=Tr P(H(v))/4 and H(v)=γ5(D+diag v) affine in the real profile v. `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §2 (5), §3 (6), supplies the **uniform complete** mass/link Hessian bound C(1+logβ)² in the real cube ||v||∞≤κ/β, and genuine MGF. Use `hodge140.md` 14ef665f9fa9043de0063f0fdf6adea6184abf99 §§1–2 for exact normalized real cosine h (||h||₂=1, ||h||∞≤√2/√V where V=N^4), real centered g=∑h_x(q_c,x−Eμq_c,x) and its R140 two-clock coefficient at the fixed homogeneous base mass. No alterations to the function after release or to H0=d*μd. 

Fix any actual U, set p_U(z)=F_c(U,z h) with its real base mass implicit, z a real parameter. Trace powers of an affine matrix are ordinary scalar polynomials in z of degree ≤R, even when the matrix coefficients **do not commute**. Define T_*=κ√V/(2√2 β); throughout [-T_*,T_*] the full mass profile stays in the R134 cube. The constant homogeneous center and all-AP signs are held fixed, no trajectory retuning. The actual operator-norm Hessian implies ||p_U''||∞≤L=C(1+logβ)² on this interval, identically in all compact fields and all admitted masses. The real univariate polynomial Markov derivative inequality on [-1,1], ||q'||∞≤(deg q)²||q||∞, applied to q(x)=p_U''(T_*x), gives
  ||p_U'''||∞ ≤ (max(R−2,0))² L/T_* ≤ J_N=C polyβ/√V.              (1)
If deg p<3 the derivative vanishes. This step uses neither analytic continuation of the signed Pfaffian nor a third derivative bound inferred from a bounded Hessian of a generic smooth function: **the actual finite degree is essential**. No factor V or trace dimension enters after the native Hessian estimate.

## 2. Normalize the two source weights before subtracting

Write σ=±1 and fix ε>0. Put d=p'_U(0)−g, independent of U, and v=p''_U(0), |v|≤L (this is an observable, not a fitted constant). Removing the deterministic factor exp(σεd) does not change the normalized perturbation. For ε≤T_* define Y_σ=exp(p_U(σε)−p_U(0)−σεd). The genuine Taylor estimate from (1) is
  log Y_σ=σεg+ε²v/2+r_σ,     ||r_σ||∞≤J_N ε³/6.                 (2)
Both signs see precisely the same v at the same underlying base configuration; the remainders need not be odd or equal. Let B=B0_m in R134 (6), enlarged by a fixed constant so B≥1 and B≥L. At each admitted mass, the genuine Eμ exp(±c g/√B)≤C_c for any fixed c on all cofinal cutoffs (the Fourier profile sup is O(V^-1/2)). In particular, for any fixed nonnegative integer k and |ε|√B≤1, 
  Eμ[|g|^k exp(2|εg|)]≤C_k B^(k/2).                              (3)
Indeed |x|^k exp(2|x|)≤C_k(exp(3x)+exp(−3x)) for x=g/√B. This bounds moments of the true delocalized mass mode, not independent link variables. For the selected scaling, also ε²L≤1 and J_N ε³≤1.

With A=(g²+v)/2 and these smallness assumptions,
  Y_σ=1+σεg+ε² A+E_σ,
  ||E_σ||_(L²μ) ≤ C ε³(B^(3/2)+J_N).                              (4)
Here is a complete remainder bound. Set x=σεg, z=ε² v/2+r_σ, |z|≤C(ε²L+J_N ε³) with bounded sup. Expand exp(x+z)=exp x exp z. Subtract 1+x+x²/2+ε²v/2, grouping as
 (exp x−1−x−x²/2) + (ε²v/2)(exp x−1)
                    + exp x (exp z−1−ε²v/2).
The first has magnitude ≤C |x|³ e^|x|. The second is ≤C ε²L |x|e^|x|. The final term is ≤C e^|x|(J_N ε³+ ε⁴L² + J_N² ε⁶), using |exp z−1−z|≤C|z|² and the bound on r_σ. By (3), ε√B≤1, L≤B and J_N ε³≤1, the three L² norms sum to (4), uniformly in the selected law without using an all-field small bound for εg. At the larger joint-calendar drive ε√V may diverge, so an all-field expansion in εg would be invalid.

Write Z_σ=EμY_σ=1+ε² EμA+EμE_σ, since Eμg=0. Jensen gives Z_σ≥exp(−Cε² L−J_N ε³/6)≥c. Also |Z_σ−1|≤C ε²(B+ε J_N) by (3)–(4). For the actual normalized ratio ρ_σ=Y_σ/Z_σ and T_σ=1+σεg+ε²(A−EμA), the exact predivision remainder is
  Y_σ−Z_σ T_σ= E_σ−EμE_σ−(Z_σ−1)(σεg+ε²(A−EμA)).
By (3), the bracket's L² norm is ≤C(ε√B+ε²B)≤C ε√B. Therefore
  ||ρ_σ−T_σ||₂ ≤ C ε³(B^(3/2)+J_N).                               (5)
The random v term, E v, g² and E g² must all be retained in T_σ; subtracting independently unnormalized experiments does not establish (5). They now cancel between the two true normalized releases:
  W_sym=(ρ_+−ρ_-)/(2ε),  EμW_sym=0,
  ||W_sym−g||₂≤C ε²(B^(3/2)+J_N).                                   (6)

## 3. What the physically normalized statistic measures

Use the two-clock heat difference D=exp(−sH0)−exp(−tH0), s<t the R140 clock choices. H0 is the stochastic generator at the *base*, not two perturbation-dependent evolutions. With the frozen measuring observable g, the scalar symmetric statistic is
  Q_sym=(E_(μ_+) Dg−E_(μ_-) Dg)/(2ε)=<W_sym,Dg>_μ .
Since ||Dg||₂≤2||g||₂≤C√B, the physical difference from the genuine linear susceptibility obeys
  a^-2 |Q_sym−<g,Dg>_μ| ≤ C a^-2 ε² (B² + J_N√B).                  (7)
This applies individually to both equal-length R140 real modes; sum the errors in their axial-minus-diagonal contrast. Multiply by the bounded factor 4/p_phys^4 from R140 (physical frequency bounded above and away from 0). Other already-paid R140 cut/Taylor errors are still present. At selected B=O(β^(1/3)), J_N≤polyβ/√V →0, and the stated ε=a β^(-1/3−η) gives O(β^(-2η)); the profile stays strictly inside its admitted real-source cube. Still not an estimate of the value of κ nor of the retained slow anisotropic covariance. Two signs per mode means four actual positive-law preparations, not four interacting signed tilted ensembles. In the historical separately centered average, the known first moment of B does **not** justify replacing E_m B² by (E_m B)². This larger symmetric calibration is stated on the pressure-selected masses only; use the separately established weaker forward calibration for the average. No claim here of matching two large symmetric drives between the reflecting and unrestricted prior; the R142 finite-drive boundary estimate at ε=N^-9 remains distinct.

The real finite polynomial Markov bound, exponential estimates and native quantitative spectral interface are analytic. Strict finite Lean and exact rational checker only certify the explicitly tested normalization/cancellation, derivative rescaling, finite Taylor fixtures and budget algebra, not the physical continuum.

**Executed receipt (native Dot).** `python3 -I -B verify_symmetric_drive142.py` exited 0 on four authentic input blobs, 54 actual finite noncommuting matrix trace-degree fixtures, 42 exact Chebyshev Markov-extremal rescalings, 360 true normalized individual-sign Taylor enclosures, 180 symmetric real-tilt entries, 45 control rosters exhibiting the uncancelled one-sided term, 24 rational selected-calendar exponent checks. Native Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true SymmetricDrive142.lean` exited 0 on first strict compilation; five finite declarations printed only propext/Classical.choice/Quot.sound. Neither the semigroup estimates nor the uniform interacting field proof is formalized by those five helpers.
