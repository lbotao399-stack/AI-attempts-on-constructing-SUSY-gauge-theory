# R92. Original plaquette-action channel of the Wilson–Majorana mass mark

**Authorship.** Human operator Renko6626. Native Dot Astra r92_pressures derived and checked the argument; native Dot root integrates and arranges independent review. No Codex.

**Scope.** D06 · Issue #300 / PR #303, original all-antiperiodic (AP) Wilson–Majorana. This is a restricted actual-law covariance estimate for the gauge-action component identified by the R91 flat mass-source jet. It is a two-parameter average / cofinal selection, not a theorem at a prescribed bare trajectory. No change of regulator or physical source; no D06 closure.

**Inputs.** Use the PR #303 snapshot `b5b294fc6074e01c5488944eef751e0d09d18145`. The R78 positive comparison [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md) (blob 69cec95f49d52927e6a12e564e7cd27e2de68d43) compares bounded gauge spectators in the *same* law to the normalized signed all-AP vacuum, with errors still superpolynomial in N after any fixed polynomial-volume loss. R84 [center_quotient_covariant_transport.md](center_quotient_covariant_transport.md), (1), bounds every fixed plaquette first moment by C/β. Native all-AP four-axis positive transfer: `critical_mass_all_ap_reflection.md` (owner commit 548321c0d44bf166c895ad11d69bf25978425a54, blob be98d82487246de323997d672db2f502a037ea08), `source_transfer_theorem.md` (owner commit dca73e7869c364b5a1a712f1da1ce65a6974ef6a, blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5, (3)–(8),(19)–(25)); all-AP trace rather than a twisted supertrace. For mass averaging see [mass_selected_variance.md](mass_selected_variance.md) (6e375e82bda22bd6461ccc709a09c4aae4006424), (1)–(5), and [actual_scalar_source_entropy.md](actual_scalar_source_entropy.md), §1; q=q_r is the R78 point mass derivative of the positive compressed log density, with the R78 fixed-degree gauge spectator comparison and inverse-polynomial mark comparison (errors superpolynomial). R91 [actual_soft_mass_threshold.md](actual_soft_mass_threshold.md) (2c1c546a91fd3e08495c2bd2c62a18cba70957cb), §3, fixes the sign and normalization of c_r below. Earlier neither the flat jet nor a plaquette one-point moment by itself controls the momentum supremum estimated here.

## 1. A reflection-even one-slab action source at every coordinate cut

Write I_μν(z)=1−½ tr_f U_μν(z), μ<ν, and E=Σ_(z,μ<ν) I_μν(z). For the four-cell with lower vertex x put
```
e□(x+½1) = (1/4) Σ_{μ<ν} Σ_{s∈{0,1}^{complement of μ,ν}} I_μν(x+s).
```
Exactly 24 faces; each plaquette belongs to four 4-cells, so Σ e□=E. Reflection reversing any coordinate about the center of its unit slab interchanges opposite faces and/or reverses plaquette orientation; real fundamental trace is unchanged. The whole mark is gauge invariant and lives on a **closed** one-step slab in each direction.

Let ω be the normalized original signed law. On any cut, let T≥0 be the positive all-AP physical transfer (Gauss-projected; all local Fock factors retained), with partition trace Tr(T^N)>0, up to harmless common normalization. In a fixed transverse real profile f introduce the centered slab mark F=Σ_y f(y)(e□(½,y)−ωe□). B_f is the one-step kernel with this scalar spectator inserted *before* temporal-link integration: equivalently use the unmarked symmetric transfer with its two endpoint factors and mark its electric link kernel at both spatial boundaries and intervening temporal links. Boundary spatial marks are scalar multipliers commuting with endpoint Fock factors. Time reflection reverses the temporal links, interchanges the boundaries and takes the adjoint in Fock space; gauge invariance and F's midpoint symmetry give B_f*=B_f, preserving the Gauss sector. Finite-lattice compact integrations of the bounded spectator and smooth electric kernel and finite Fock factors give a Hilbert–Schmidt one-step kernel (also after projection). For distinct slabs at lag t,
```
ω(F_0 F_t) = Tr[T^{N−t−1} B_f T^{t−1} B_f]/Tr(T^N)
           = ||T^{(t−1)/2} B_f T^{(N−t−1)/2}||²_HS / Tr(T^N) ≥ 0.  (1)
```
This is a marked-step sewing identity, not the insertion of a boundary observable between *two* half steps on each side. At t=1 and t=N−1 a zero power is the identity: adjacent marked slabs integrate their common spatial boundary exactly once. Within a single slab (t=0) there is one kernel with two marks, generally **not** B_f². No sign of that contact is needed. No reflection positivity is assigned to μ_r.

For transverse momentum p take the two real profiles cos(p·y), sin(p·y), each divided by the square root of the transverse volume, and add (1). Translation invariance gives the cosine transverse transform G_p(t) of the connected two-point function. The partial complex transform is actually real by the symmetry that inverts all transverse coordinates at fixed time (or by time reversal and joint stationarity); half-lattice phases of the center cancel in the covariance. Thus for full Fourier transform with no volume prefactor and periodic momenta,
```
Ĉ_{ω,□□}(0,p)−Ĉ_{ω,□□}(k_i,p)
     = Σ_{t=1}^{N−1}(1−cos(k_i t)) G_p(t) ≥ 0.                 (2)
```
Alternatively pair t,N−t by reflection through a marked-slab midpoint, which leaves the transverse coordinates unchanged. Iterating (2) on the four equivalent original AP cuts gives Ĉ_ω(k)≤Ĉ_ω(0), for every k, including the endpoints at adjacent lag. Apply R78 to bounded one- and two-slab gauge spectators and their mean products, summing V=N^4 errors; the cost is still sp, uniformly in k. For the positive μ_r,
```
0 ≤ M_□ := max_k Ĉ_{μ_r,□□}(k) ≤ Ĉ_{ω,□□}(0)+sp.               (3)
```

For a scalar centered at integer sites rather than cell centers, define e_s(x)=2^-4 Σ_{ε∈{0,1}^4} e□(x−ε+½1). This is a site-hypercubic scalar, sums to E, and has the same plane-wise locally constant flat curvature coefficient t²/8, since all its averages preserve constants. It is not asserted to equal the minimal clover stencil. Its exact Fourier multiplier is Π_j cos(k_j/2) on center vs vertex coordinates, so under μ_r,
```
Ĉ_{ss}(k)=Π_j cos²(k_j/2) Ĉ_{□□}(k),    0≤ M_s=max_k Ĉ_{ss}(k)≤ M_□. (4)
```

## 2. Fixed-mass pressure derivative followed by compact parameter averaging

Put ℓ_N=log N; β=λℓ_N, m=−u/ℓ_N, K=(log V)/β=4/λ. Take any compact positive λ,u rectangle such that all b=λu lie in a common *interior* subpole strip, with fixed slack at both endpoints. For example take N=3·2^j with j→∞, L the smallest power of two ≥√β, whence √β≤L<2√β and N/L even eventually; if a native lower length constant is specified, apply the same rounding to that constant times √β, inside its prescribed dyadic window. Use only admitted strict constants for these tilings. Compact-uniform native estimates are the ones with the fixed subpole margin, bounded log V/β, and bounded length ratio; R78 sp losses are uniform on this set. In particular the positive R78 representative, and its polynomial cutoffs, can be chosen separately at each (β,m).

In the following derivative hold u and N fixed, hence **m fixed**, and use the original unnormalized signed partition Z=∫ dU exp(−βE) Pf(CD_m), with fixed Haar measure and β-independent fermionic normalization. The reflection trace gives Z>0 in its chosen orientation. Define p(β,m)=log(Z)/V. Direct finite integral differentiation (never log-differentiate a pointwise signed Pfaffian) gives
```
p' = −ω(E)/V,                 p''=ω(E;E)/V=Ĉ_{ω,□□}(0).        (5)
```
These primes are β derivatives only. R84's local first-moment bound and R78 transfer back to ω yield |p'|≤C/β. The signed Hessian need not be assumed nonnegative. Combining (3)–(5) and integrating over λ at fixed u gives
```
∫_{λ−}^{λ+} ℓ_N² M_s(λ,u)dλ
 ≤ ∫ ℓ_N² M_□ dλ
 ≤ ℓ_N [p'(λ+ℓ_N,m)−p'(λ−ℓ_N,m)] + sp ≤ C,                  (6)
```
uniformly in u. This is an extensive bound on an arbitrary gauge-action smearing in the positive rough-field law after averaging β, not the zero-mode of a single configuration. No cutoff or selected mass was differentiated, and no claim of a pointwise β^-2 pressure Hessian at a prescribed β is made.

At fixed λ the R87 mass average applies to this interior subinterval (or by positivity enlarge it to the common strict strip and account for the bounded length ratio; du=ℓ_N |dm|). For the actual compressed mark let M_q=max_k Ĉ_{μ_r,qq}(k). Then
```
∫_{u−}^{u+} ℓ_N^(-15/16) M_q(λ,u)du ≤ C.                     (7)
```
Parameter averaging always follows **per-parameter centering**; it is not covariance of a mixture. From (6),(7) the nonnegative cost Z_N=ℓ_N² M_s+ℓ_N^(-15/16)M_q has uniformly bounded rectangular integral. Fatou gives finite liminf for almost every fixed pair (λ,u). Select a subsequence realizing a bounded cost on that pair. Both estimates hold there simultaneously, at fixed K=4/λ and fixed b=λu, hence m=−b/β exactly. This is not selection at a prescribed K or b, not a full-sequence pointwise estimate, and not selection of a SUSY Ward mass.

## 3. What is paid in the compensated mass source

In R91 units (i σ_a/2, unordered planes) the locally constant curvature coefficient of q_r is c_r=−κ_r/2=1/(12π²m)+O(log β). Since I_12=1−cos(t/2)=t²/8+O(t^4) on constant Cartan flux, put α=8c_r. The translation invariant deterministic α obeys |α|≤Cβ on the rectangle. With δ denoting centering at this (β,m) in μ_r define Y=αδe_s, R=δ(q_r−α e_s). Then δq_r=R+Y **exactly**, and the leading constant-curvature flat jet cancels in the compensated mark. This is a choice of reference component, not a new renormalized source and not an estimate of the gauge-field Taylor remainder.

Equation (6) gives ∫_λ max_k Ĉ_YY(k)dλ≤C at each u. Positivity of the joint Fourier covariance matrix for (δq_r,Y) in μ_r, followed by Cauchy–Schwarz on the parameter rectangle, gives
```
∫∫ max_k |Ĉ_{qY}(k)| dλdu ≤ C ℓ_N^(15/32).                    (8)
```
On the cofinal selected fixed pair one likewise has M_Y=O(1), max_k|Ĉ_qY|=O(β^(15/32)); no corresponding O(1) on M_R follows. Restoring original bounded-mark moments after R78 only adds sp with the indicated polynomial costs; do not identify the signed original fermion insertion at contact with a disconnected same-history product, or transfer positivity to signed mass marks.

Equivalently at fixed physical P=Na and f bounded, the gauge contribution with engineering normalization X_2=a^-2 a⁴ Σ_x f(ax)Y_x has Var(X_2)≤M_Y a⁴Σ|f|², bounded in the stated senses. At the physical a^-3 normalization one still loses a^-2 in this variance bound. No decay across a fixed positive physical separation follows from a bounded Fourier supremum, no control of the residual intermediate-band source, no mass-gap, and no completion of D06/H3. A stronger fixed-parameter pressure estimate or a physical intermediate-band bound on the compensated mark would be genuinely additional input.
