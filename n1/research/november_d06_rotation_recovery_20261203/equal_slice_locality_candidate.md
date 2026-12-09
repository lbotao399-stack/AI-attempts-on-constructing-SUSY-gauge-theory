# R102: original equal-slice mixed mass contacts, physical locality and a fixed-volume ultrasoft gap estimate

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626. Native Dot root derivation, candidate for independent native AI review; input `bd59a45a1b48d021b885cb7f7d531001a2894a89`, frozen D06 `496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex. Only the complete additive even scalar mass insertion on the original compatible all-AP strict negative subpole; no claim on arbitrary graded or coincident renormalized sources. R100 proved the same-site contact for the zeroth spectral moment; here we retain the entire mixed spatial same-slice contact and all fixed-arity separated source jets. This permits a **single actual axis all-clock** angular representation of the physical two-mass remainder without assuming that distinct-site equal-time Hessians already are transfer products.

## 1. Actual native slice source, bounded rank and exponential overlap

Use R90 `actual_mass_slice_residual.md` (blob `820096e05e7f4f20cba46107a693140e44e1b0e2`), R100 `r100_full_mass_contact_candidate.md` `7971f3653004e595169240354d26f1ab34ecf507`, review `411ca18b1dee3a62bc5849c7683552e962fcbe3b`, native `source_transfer_theorem.md` at `dca73e7869c364b5a1a712f1da1ce65a6974ef6a` blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`. Original positive transfer X=L*G_B L on Gauss-neutral full hole Fock Hilbert space, G_B=Γ_h(B^T) by the fixed complementary identification, B=(1+m)I+W_s≥cI. U X^(1/2)=G_B^(1/2)L is its true relative unitary polar (R90, dense range, injective). Spatial AP shifts unitary with native seam, spin and adjoint color fixed. For each position y, site projection P_y of rank six, let

    H_y=(B^-1/2 P_y B^-1/2)^T,  M_y=dΓ_h(H_y),   A_y^raw=U* M_y U.

All H_y are finite rank, norm ≤C, gauge-equivariant multiplication on the actual spatial history. Site operator A_y^raw is bounded on the physical space independently of V_s, through the full Fock second quantization rank bound. Subtract its actual thermal mean for A_y. No assuming the occupation distribution at a held spatial gauge field is tracial. For n real independent additive parameters τ_i at (not necessarily different) sites y_i on that single slice, the native relative polynomial is exactly

    G_B^-1/2 G_{B+Σ τ_i P_{y_i}} G_B^-1/2=Γ_h(I+Σ τ_i H_{y_i}).         (1)

We keep τ_i as independent additive coordinates; this is not a second derivative in a logarithmic mass coordinate. The original partition with marked slice is Tr[X^(N-1) L*G_{B+Σ τ P} L], and differentiating (1) gives the relative derivative U* [the mixed Γ derivative] U inside the genuine thermal trace Tr(X^N ·)/Z. No signed conditionals, no bad-field inverse. For spatial B itself use the same R90 norm convergence: B=(4+m)I−(1/2)Σ_{j=1}³(T_j+T_j*), where T_j combines original adjoint spatial transport and AP sign, and 3/(4+m)≤ρ<1 uniformly (eventually |m| small). Its inverse has series with length-l term norm ≤Cρ^l and propagation at most l. Thus at every original spatial history, shortest torus graph d_s,

    ||P_y B^-1 P_z|| ≤ C exp(−c d_s(y,z)).                            (2)

The same estimate holds under transpose and adjoint, no expansion in a gauge chart or probability. For any ordered list of sites y_{i_1},...,y_{i_j}, transpose reverses the product, and B^-1/2 endpoints cost O(1). Each intermediate P_i B^-1 P_{i+1} has (2), hence

    ||H_{i_1}...H_{i_j}||_1 ≤ 6 C^j exp(−c Σ_{l<j} d_s(y_{i_l},y_{i_{l+1}})).       (3)

Here ||·||_1 is the one-body trace norm, rank at most six. In particular product overlaps are uniformly exponentially localized even on rough configurations, not only in expectation. Unitarily polar transport *the whole* fiber product; do not move gauge-dependent U or B through the electric operator.

## 2. Exact mixed derivatives and all fixed-arity separated jets

Write E_j(K_1,...,K_j) for the symmetric multilinear mixed derivative at zero of Γ_h(I+Σ_{l=1}^j s_l K_l), on the full exterior direct sum. It is the sum over injections of j labels into distinct tensor slots on each exterior power, followed by restriction to that antisymmetric sector; equals the indicated coefficient since each label occurs once. E_1=dΓ_h. The dimension-free bound

    ||E_j(K_1,...,K_j)|| ≤ ∏_l ||K_l||_1                             (4)

holds for arbitrary (possibly non-Hermitian) finite matrices. Proof: by multilinearity decompose each K_l into rank-one |u_l><v_l| of unit vectors times singular value. For rank one, on exterior algebra the corresponding distinct-slot sum is the normally ordered product c†(u_1)...c†(u_j)c(v_j)...c(v_1) (CAR with unit one-body convention), of norm ≤1. This identity follows directly on an ordered wedge by choosing j distinct positions with the exterior replacement signs; reverse annihilator order removes precisely the sign of reordering. The inequality then follows by summing the singular values of each K, with no dependence on the total occupation or V_s. In case of uncertainty about the exact sign, the same norm estimate follows by writing the rank-one mixed coefficient as the wedge of the j creation vectors and j annihilation covectors; CAR gives the displayed product. This includes repeated vectors or coincident sites; its norm may then be zero. All functions are bounded multiplication before U; projection to Gauss-neutral preserves the bound.

For fixed label order 1,...,n, the exterior representation is multiplicative: Γ_h(Π_i(I+τ_i H_i))=Π_i Γ_h(I+τ_i H_i). Taking the mixed coefficient for each variable once at τ=0, expanding the one-body product and using E_j, gives the **exact ordered set-partition identity**

    M_1 ... M_n = Σ_{π partition of [n]} E_{|π|}( H_{B_1},...,H_{B_|π|} ),
    H_B=Π_{i∈B in increasing order} H_i.                              (5)

No extra factorial: Taylor of the finite polynomial Γ(I+K) has E_j(K,...,K)/j!; for a partition into j distinct blocks the j! orders cancel; each full variable appears exactly once. The singleton partition is precisely the mixed native relative jet from (1); each other partition contains a block of size ≥2, and (3),(4) bound its operator norm by C_n exp[−c Σ_{blocks}Σ_{consecutive in block}d_s]. There are finitely many partitions at fixed n. Thus replacing the true mixed native insertion on that same slice by any ordered product of the raw A_{y_i}, after the same U transport, has error O_n(exp(−c d_min)) whenever all marked spatial sites are pairwise separated by d_min, uniformly in the actual original gauge histories and full physical space. By the same argument centering/polarization and finite connected cumulant subtraction preserve the corresponding fixed n estimate (uniform one-site means are O(1)). In a larger thermal word of fixed bounded local marks on other slices, insertion of an operator error of norm ε has absolute normalized trace cost ≤ ε product norms by Schatten Hölder: the powers X^{l_j} with nonnegative l_j summing N have p_j=N/l_j, norm ||X^{l_j}||_{p_j}=Z^(l_j/N), zero powers operator norm one. Nonphysical bounded fiber errors need to remain gauge-equivariant; all terms of (5) are. On guarded compact physical separated same-slice sites, d_min≥c/a, so after any fixed polynomial engineering or site-summation factor these contact-product differences are superpolynomial. This result does not claim a summable uniform bound after integrating unrestricted coincident multi-point tests; lower partition blocks carry actual contact distributions which must be included and renormalized. It does not resolve correlations between separated time slices or gauge mixing.

At n=2, exact commutator [A_y,A_z]=U*dΓ_h([H_y,H_z])U, norm≤C exp(−c d_s(y,z)); follows by subtracting the two orders in (5), since E_2 symmetric. Thus even complete normalized additive site mass operators have genuine exponentially local equal-slice commutator within the full original polar transfer, independent of gauge signs. This is a bounded bare equal-slice operator estimate; no claim on real-time spacelike locality or reconstruction of unbounded full graded fields.

## 3. Exact two-site contact and all-clock original angular representation

Let H_N(t,z) denote the full connected original independent additive mass Hessian in R99 `full_mass_candidate.md` `39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d` and R100. For t≠0 mod N, H_N is the true distinct-slice transfer correlation. At t=0, using symmetrization of (5) at n=2,

    H_N(0,z)=Re <A_0 A_z>_N − <U*dΓ_h[(H_0 H_z+H_z H_0)/2] U>_N.     (6)

Here A are centered, H_0 denotes the local one-body rank-six source at site 0 (not the free Dirac symbol); the expectation on the right uses uncentered one-body contact, not the two-centered product. The second term is real, may have either sign at z≠0, and by (3),(4) is bounded C exp(−c d_s(0,z)). At z=0 it agrees exactly with R100 contact. No approximation of B^-1 or fermionic trace required. Define the genuine all-clock C_A(t,z) by the thermal transfer two-point including equal-slice product at t=0 (take real part as needed). Then H_N−Re C_A supported in t=0 with the above exponential bound. On the original scalar angular test ψ from R61, proper hypercubic averaged, fixed compact physical chart with zero jets through order three and spherical mean zero,

    |a^-2 Σ_z ψ(0,az)[H_N(0,z)−Re C_A(0,z)]|
    ≤ C_ψ a² Σ_z d_s(0,z)^4 exp(−c d_s(0,z)) ≤ C_ψ a².              (7)

All statements uniform m in strict strip; genuine gauge loops/physical AP vs all-AP and direct fermion contributions are paid separately by R61/R78 original comparison O(a²β^8)+sp. Thus at either fixed P=Na with guard or joint exhaustion, the original physical H3 two-mass angular remainder equals

    a^-2 Σ_{x=(t,z)} ψ(a x) Re C_A(t,z) + O_ψ(a²β^8)+sp.              (8)

The contact in (7) has no accidental time-normalization factor. It holds for an unsplit original axis, not just axial chart t≥cb. Re C_A on that original axis is represented at **every time**, t=0 included, by original joint local forward measure μ^+ as in R100 `physical_next_candidate.md` `f7a028bb5d77e36a05c471c9fcf75a4f61c7d899`: sum of forward e^(-t h)e^(i k.z) and strict return e^(-(N−t) h)e^(-i k.z), t in {0,...,N−1}. Every ordered tied eigenpair counted once in forward, not doubled; use nearest physical representative in ψ and actual periodic clock. The complete local mass centered transfer source is uniformly bounded, so finite cut spectral measure finite; no need for Fourier interpolation at t=0. This is a genuine exact all-clock formula at physical normalization up to paid local contacts. It is not an excuse to use high-gap suppression at t close to 0 with large spatial separation, where the four charts of R101 remain useful.

## 4. Fixed P: actual very-soft zero transverse momentum, including strictly positive gaps

R101 `far_transfer_candidate.md` blob `8eecfb431ea3751ecf95ead4514eab20d84990ac` gives true all-clock B_m static price from nonnegative complete logmass contact and signed pressure at common refined mass (or normalized per-mass average) B_m=O(β^(1/3)), μ^+([0,H]×{0})≤C B_m(H+N^-1)/N³, including true ties. Its exact h=k=0 angular contribution is already paid by radially guarded test. Formula (8) allows a longer exact fixed-P low-gap removal on **one** original axis. For k=0 and h>0, combine both true arcs:

    e^(-t h)+e^(-(N−t) h)=2 e^(-Nh/2) cosh((N/2−t)h).

For 0<h≤H≤c/N, subtract the t-independent 2 e^(-Nh/2) inside the pairing; for equality h=0 subtract its single constant 1. Every such constant multiplier is bounded and angular pairing with ψ is superpoly by exact Poisson/compact smooth cubature and integral ψ=0 (zero spherical mean); after a^-2 price it stays superpoly on the guarded joint or fixed torus. The remaining factor is uniformly ≤C(NH)² (cosh y−1≤C y² for bounded |y|). Hence by positivity of actual μ^+, and O(a^-4) sites in guarded compact support,

    |a^-2 Σ_x ψ(a x) (the k=0,0≤h≤H spectral portion of Re C_A)|
      ≤ C_ψ a^-6 B_m/N⁴ (NH)² + sp
      = C_ψ B_m H²/(a^6 N²)+sp.                                  (9)

For fixed P, N=P/a, this is C_{ψ,P} B_m H²/a⁴+sp, so any **H=o(a² β^-1/6)** is physically negligible even with the actual return/tie weights. This is not true for all gaps h=Θ(N^-1) by this argument; fixed P has genuine thermal/volume anisotropy. On joint N~a^-2 the entire k=0 frequency was paid by R101 sparse sectors. Formula (9) uses a centered but not altered physical source; the dropped constant is paid by the angular test, not an asserted zero static sector or arbitrary midpoint deletion. No nonconstant law can be discarded. The source-specific collective bands h,k~a still need two powers or signed angular cancellation, and D10 remains essential.

This partial result extends R100 singleton contact and R101 physical all-clock interface to actual mixed same-slice scalar sources and an explicit fixed-P ultrasoft spectral portion. No full H3, tuned trajectory, common graded hierarchy or route/score/G claim. Independent audit and exact finite verification required.
