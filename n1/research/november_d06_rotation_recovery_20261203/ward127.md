# R127: the one-bin diagonal Ward debt is a positive norm of the bare original E14 breaking

D06 **Issue #300**, evidence **PR #303**; human operator Renko6626, native Dot Astra mathematical author, independent review requested; no Codex. Input 381729804aa84c558ad1c9e83e4a4eabf4c2e958, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original Wilson–Majorana all-AP positive physical transfer, gauge-periodic links, per-mass centering on the strict inner subpole, beta=4 log N calendar. Keep actual contacts and thermal arcs. This is about the complete microscopic E14 **stress**, not the scalar mass insertion, the tuned trajectory, or D06 closure.

**Claim.** Put B0=W³+W N^-gamma with gamma=0.0015137944378468996… from R126 (and allow a fixed poly(beta) in budgets). Let the spatial soft cube K_W have harmonics |p_j|≤C W, W≥c/N. A(v,p) is the real folded literal diagonal S_(tau,tau) self; B(v,p) is the full contracted shear self as in shear126.md, *not* a diagonal sum. The first Ward debt is DB=B−sin²(v)A. We prove:
1. Uniformly at every nonzero clock bin, ∫_K sin²(v)|A(v,p)|≤poly(beta)W³. Thus at one actual v~W, ∫_K |DB|≤poly(beta)W³, and the even diagonal strict DC mass at h~W costs at most poly(beta)W. These are unnormalized spatial lattice integrals N^-3 sum, not unit physical-profile bounds.
2. At v~W, the **positive** part of DB is already ≤poly(beta)W²B0 after spatial integration. Up to this paid error in the *squared-norm budget*, the remaining absolute DB test is equivalent to a positive, single-source measurement of the original **site vector V_tau** in (23), Wilson specialization (29)-(30). Only true strict transition energies between l=W sqrt(B0/N) and H=min(H0,sqrt(W³/B0)) need be tested, for any fixed H0>0. Its DC weight is multiplied by W²/(W²+h²), both arcs retained. At W~1/N this is the interval of orders N^(-2−gamma/2) to N^(-1+gamma/2); exact constants and a poly(beta) in the scientific budget are allowed. The remaining middle-band smallness beyond the unconditional W³ ceiling has **not** been proved. No G, grade or route change.

## 1. Two hard readings isolate a positive oscillator-strength sum

Use R111 common cell 4bdf72ddcc85b10cab6873270fa63bec573754a5 and positive spectral stress 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b; R116 eigenentry Ward 9dcfa3f04d992cad12cac8b5b1fedf37f29e49bc; R126 complete shear/diagonal 431557479446b457c7d37c4fa360c64019624763, reviewed 995fcec15b72ddee5208e0c10e2cb993be03fa02, clock cumulative f526a89450acc68b9835e4c926135eed6ffd2a45 and true mixed hard rate fe5dcc548e258e2e7fdee27c526aa12cb5ed6765. Fix common finite half-cell slab width d. Let x=2−2cos v, P(x)=x(1−x/4)=sin²v; strict pairs q=e^-h in (0,1), s=(1−q)²/q, sigma=sinh h, sigma²=s(1+s/4). Choose m>d+4 separated actual hard nodes Z_a in a fixed compact subinterval of (0,4). In addition take one actual **hard pivot t** strictly below all these nodes, a fixed distance from zero and the first node, on each cofinal grid (choose nearest actual lattice bins to prescribed separated angles). I is the polynomial interpolant of degree <m on the Z's. Every node and pivot separately satisfies ∫_K|A|≤poly(beta)W³ by the *actual diagonal* R126 source audit including original gauge/Haar and original diagonal kinetic flips.

Denote the exact intrinsic DC norm measure for the even diagonal by dD_A, on strict pairs only. In R111 unordered slab notation dD_A=q^(-d)(1−q^N)(1+q)/(1−q) dw_A(q); equivalently it is the common positive intrinsic thermal weight (1−q^N)(1+q)/(1−q) times the actual squared eigenentry (with p_i=λ_i^N/Tr X^N, same folding of real profiles and pair orientations as R111). A common pad cancels the q^d in dw. Define
```
 Φ_s(x)=(s+x)^(-1) ∏_a (Z_a−x)/(Z_a+s).
 L_x A=A(x)−I[A](x)=∫ s Φ_s(x) dD_A,         0<x≤t.
```
The full finite cyclic even two-arc sum gives this identity pointwise before integrating. Actual overlapping-clock coefficients are fixed-degree cosine polynomials; q=0 endpoint and equal-eigenvalue branch at nonzero bins are likewise removed, with *no assertion that physical contact is local in transverse coordinates*. R111 single-bin argument and R126 §3; no divergent q^(-d) contact integral is split off. The extra hard pivot gives a nonnegative genuine budget ∫_K L_t A≤poly(beta)W³, since all the hard Lagrange coefficients are bounded. For 0<x≤t,
```
 0 ≤ x Φ_s(x) ≤ t [∏_a Z_a/(Z_a−t)] Φ_s(t).
```
Indeed x/(s+x)≤t/(s+t), with the node factors controlled individually. This controls x L_x A even as x approaches the first positive bin. Lagrange weights of I stay bounded throughout [0,t]. On x≥t the already genuine hard estimate applies. Hence the claimed all-bin sin²(v)|A| bound; at v=0 it is trivially zero at each finite cutoff, not a bound on |A(0,p)|. Likewise Φ_s(t)≥c_H0 for 0<h≤H0 fixed. Therefore the *whole*, not just a dyadic piece, satisfies
```
  ∫_K ∫_(0<h≤H0) sinh²(h) dD_A ≤ C_H0 poly(beta) W³.              (1)
```
In particular ∫_K D_A(cW≤h≤CW)≤poly(beta)W. This is a positive oscillator-strength bound on true matrix entries; ties carry no derivative and are not asserted absent. It is stronger than simply hard-interpolating a noisy soft reading without the common positive kernel. R126 ∫_K|B|≤poly(beta)W²B0 and W²B0≤2W³ for W≤1 prove the first absolute-DB ceiling.

## 2. A sign-controlled exact soft budget for the single *bare vector breaking*

Fix x=z(v)~W², 0<x<t/2. Set
```
 K_x(s) = P(x) Φ_s(x)/(1+s/4).
```
It is positive and at most x/(x+s). On 0≤h≤H0 it is comparable to x/(x+h²) by constants depending only on H0 and node choices. Identity (1) and positivity give
```
 P(x) (A−I[A])(x)=∫ K_x(s) sinh²(h) dD_A.                         (2)
```
The part h>H0 in (2) costs O_H0(poly(beta)W⁵) after spatial summation: Φ_s(x)/Φ_s(t)≤C_H0 for s≥s(H0)>0, including arbitrarily large s, so use the pivot **before** undoing any high-energy pad. P(x)I[A](x) has the same W⁵ absolute budget. No separated high-energy intrinsic norm is presumed finite by itself.

Let μ denote the positive intrinsic DC *reference* measure on the forward eigenpairs, with real cos/sin folding and the spatial sum; thus D_A is its quadratic form on the A entries. Write ∥·∥_K for L²(K_x(s) dμ) on 0<h≤H0. Pointwise in spatial momentum (2)'s positive right-hand side is a positive diagonal contribution g to P A. The elementary bound ||B−(g+a)|−g|≤|B|+|a| and (B−(g+a))_+≤|B|+|a| (a includes hard interpolation and omitted high contribution) give, for D1=∫_K |DB(v,p)|,
```
 |D1−∥sinh(h) A∥_K²| ≤ poly(beta)W²B0,
 ∫_K (DB(v,p))_+ ≤ poly(beta)W²B0.                               (3)
```
The sign here is for **DB=B−P A**. In a different sign convention it is reversed. The square-root difference in (3) is at most W sqrt(poly(beta)B0). One cannot eliminate the negative part by cube parity or declare the true divergence a contact.

Let U_{jτ}=H_j T_{jτ}, the original unsymmetrized reverse spatial flux, where H_j averages the three directions transverse to j. Each complete flux has ∫_K D_U(0<h≤H0)≤poly(beta)B0, not just the symmetric combination: the R126 §1 gauge, fermionic curvature, H-EOM, H-dagger particle pairs, and remaining *actual* V mixed-kinetic component are the separate compatible self estimates of the reverse row; R117 joint gauge-representative PSD plus literal crossed loop/contact restore their full sum. The sign/coefficients do not need cancellation with the forward flux. U_{jτ} itself is odd under the actual τ half-cell reflection (R111 bond source parity and cell averages) so R126's odd clock cumulative bound applies to this bounded hard self. Here the residual mixed-kinetic “V” of R125/126 is **not** the site Ward vector V_tau below.

Use the complete exact E14 score Jτ=Vτ−ΣΔ^- T_{μτ}. R116 §3 showed the fully marked physical open kernel of HJτ vanishes by its reflected separated score square, not by setting Jτ=0 pointwise or dropping its true second-source displacement. With the literal site/cell convention, on each actual common-pad intrinsic pair one obtains exactly
```
 (HVτ)_{ji} = sinh h A_{ji} + i Σ_(a≠τ) sin(p_a) (U_{aτ})_{ji}.     (4)
```
This uses HΔ^-_a T_{aτ}=D_a U_{aτ}, H=∏ (1+translate_a)/2, and U_{ττ}=S_{ττ}. It does not assume a symmetric microscopic bond current. K≤1 and (4) give
```
 |sqrt(D1)−∥HVτ∥_K| ≤ C W sqrt(poly(beta) B0).                      (5)
```
In contrast to replacing the stress by a conserved continuum tensor, (5) identifies the actual single-source test: Vτ is the Wilson force-mismatch, Bianchi and BOTH product-increment terms of original (21) times g^-2 plus the Wilson +λ^T C {1_x,δ_1,τ D_W−[∇^c_τ,D_W]}λ/4. The Haar diagonal has already gone into T_(ττ); the displaced slots/link coefficients of (5) in E14 remain in the *contact* score. No overlap collar, no alternate improvement, and no separate mass-scalar trace contribution. In (4) H acts on the spatial Fourier entries by ∏(1+e^(ip_a))/2 and on temporal translates by the genuine shift e^h. Aligning slice/cell center changes the latter by the ordinary half-pad factor, hence the modulus is bounded above and below on h≤H0, |p|≤CW. Equivalently keep HVτ and use the common pad. For a budget up to constants on these strict bands, H can be omitted from the single-source norm without identifying differently centered entries as equal.

**Remove both energy tails at the partial spatial benchmark.** Let l=W sqrt(B0/N), H'=sqrt(W³/B0). For h≤H0 the intrinsic DC reference thermal factor is ≤2N by the geometric sum. The spatially summed unweighted local squared A entries for 0<h≤H0 are poly(beta): use its actual reflected square at a fixed separated time beyond pad (both arcs positive, exp(−t0 h)≥c there), then spatial Parseval over *all* p bounds the total by the actual local fixed-source two-point, poly(beta) by R111/R117. Restricted K_W cannot increase this positive mass. Thus ∥sinh h A∥²_(K,0<h≤l)≤C_H0 poly(beta) N l²≤poly(beta)W²B0. On h≥H' up to H0 use K≤C W²/(H')² and (1), obtaining the same budget. Both estimates transfer to HVτ by (4) and the already paid fluxes. Strict ties do not enter (2), but if one works with the actual N-weighted tie norm, (4) at h=0 reduces solely to the spatial flux and the odd-clock tie estimate pays it at O(poly(beta)W²B0). In particular at p=0 the bare Vτ matrix element between equal-energy states vanishes; no static-state gap was asserted. Restricting (5) to the remaining interval l<h<min(H',H0) changes its square-root budget only by O(W sqrt(poly(beta)B0)) (an endpoint can be retained on either side). In equivalent order estimates:
```
 D1 = O(poly(beta)W²B0)
   iff ∫_K ∫_(l<h<min(H',H0)) [W²/(W²+h²)] dD_(Vτ)
         = O(poly(beta)W²B0).                                      (6)
```
Thus a new Wilson-specific smallness estimate on this source would buy the R126 diagonal band at its spatial partial benchmark. Inequality (1) alone gives the weaker O(poly(beta)W³) for D1 and for the middle norm; (6) does not pay the improvement. For the diagonal band by itself it even suffices to use (4) only on cW≤h≤CW; its DC mass is controlled by W^-2 times the breaking DC mass there plus poly(beta)B0 and conversely (up to constants and the same paid shear). No uncentered mass mixture, unit-spatial-profile estimate, full physical Ward or D10 statement follows.

## 3. Sharpness of the *method*, not a Wilson counterexample

A bounded, local, neutral scalar in a completely explicit four-axis reflection-positive comparison theory saturates the W³ / W exponents. This explains why a second abstract positivity or contact argument cannot supply the missing N^-gamma. Do **not** substitute this model for the interacting SYM law or call this a new project obstruction.

On the periodic N^4 nearest-neighbor real Gaussian torus with covariance
```
 Ghat(k)=1/[m²+Σ_a (2−2cos k_a)],  m=M/N, M>0 fixed,
```
use f=sin φ (bounded, site-local, scalar under axis reflections), a diagonal tensor T_{μν}=δ_{μν}(1+translate_μ)f/2, and site vector v_ν=D_ν f. Then the R111 *finite divergence/vanishing score* equations hold algebraically with U=S=δ Hf, H v=ΣD U, zero shear and no contacts. These kinematic identities are all the comparator is meant to model, not the actual Wilson displacement formula, gauge content or external-source hierarchy. Native Gaussian transfer is positive on each axis by its Gaussian increment convolution sandwiched between the two positive spatial weights.

The exact covariance of f is exp(−G(0)) sinh(G(y)). Its Fourier transform is a positive series of odd normalized convolutions of Ghat, the first term exactly exp(−G(0)) Ghat. G(0)≤C_M uniformly by summing four-dimensional shells (zero mode N^-4 m^-2, and nonzero sine squares ≥c|n|²/N² in shortest labels). At a fixed hard clock u, in each convolution of order k at least one time input has circular absolute value ≥|u|/k, so that propagator is ≤C k². Allocate its k possible positions, use the momentum constraint to eliminate it, sum the other k−1 propagators with normalized Haar counting: bound C k³ G(0)^(k−1). The factorials pay the entire series uniformly. Thus the literal diagonal hard estimate and zero-shear estimate really hold for this bounded source. At W=2π/N, take just p=0 in the cube and v=2π/N; the positive first term in the exact Fourier self of Hf is ≥c/W², since its |H(v,0)|²=cos²(v/2). Consequently its ∫_K |DB|, with DB=−sin²(v)A, is ≥c N^-3≥c'W³. There is no positive-DB leakage in the comparator.

One can see that the **actual strict diagonal spectral band**, not merely a contact at v, costs at least cW here. Diagonalize spatial modes of this exact Gaussian transfer. For each real normal mode of spatial label n the symmetric one-step kernel has exponent −(y−x)²/2−ω_n²(x²+y²)/4, ω_n²=m²+Σ_sp z(2πn/N). The Hermite Gaussian kernel gives cosh h_n=1+ω_n²/2, oscillator coordinate factor 1/sqrt(2 sinh h_n), eigenvalue ratios exp(−h_n). This follows also by applying the kernel to exp(−sinh(h_n)x²/2) and its Hermite generating function (Gaussian complete square). Its many-mode finite-temperature vacuum probability is ∏_n(1−exp(−Nh_n))≥c_M>0: Nh_n≥c_M(1+|n|) in shortest labels, and the exponential sum is bounded uniformly, with a uniform bound <1 on each term. Ground-site variance g∞=N^-3 Σ_n 1/(2 sinh h_n) is bounded by the three-dimensional shell sum, including the zero mode of order N^-2. In the zero transverse momentum normalized profile of f, the vacuum→one-zero-mode amplitude is exp(−g∞/2)/sqrt(2 sinh h_0), by differentiating the ground Gaussian characteristic function, with N^(-3/2) spatial source coefficient canceling the inverse square-root mode volume. True cell averaging changes this by a factor bounded below (actual one-time translates with same sign, zero transverse momentum). This strict h_0~M/N pair has DC multiplier (1−exp(−Nh_0))(1+exp(−h_0))/(1−exp(−h_0)) comparable to N. Its positive contribution after N^-3 spatial normalization is ≥c/N, i.e. ≥c'W. Choose fixed band endpoints straddling M/(2π). Thus even genuine bounded local reflection-positive sources, tensor symmetries, hard budgets, the exact centered-divergence equation, and an actual thermal spectrum admit this behavior. Only the **use of these hypotheses alone** is ruled out for an improved exponent. The missing information must come from the Wilson source Vτ and its interactions or other actual Wilson-specific input.

## Verification

Ward127.lean covers the pivot and product-factor inequalities, exact sinh and weighted-residue identity, absolute and positive sign guards, flux norm replacement and two endpoint prices. verify_ward127.py checks seven immutable original source pins, actual finite periodic divergence/cell translations, finite cyclic hard-pivot interpolation with arbitrary signed short contacts and tied/q=0 endpoints, exact rational weights/signs and independent finite Gaussian Green/Fourier checks. These are finite validations of the stated components, not an end-to-end formalization of the analytical transfer or of continuum SYM.

Actual author replay: `lake env lean -t0 -DwarningAsError=true /absolute/path/to/Ward127.lean` against native Lean 4.36/mathlib exited 0, all nine printed declarations use only propext/Classical.choice/Quot.sound; `python -I -B r127_research/verify_ward127.py` exited 0 (7 pins; 270 cyclic pivot checks, 42 endpoint checks, 4,032 sign/weight guards, 324 four-dimensional cell identities, 122 native Gaussian Green/Fourier checks). No Taylor or continuum assumption was substituted for the native thermal bins.
