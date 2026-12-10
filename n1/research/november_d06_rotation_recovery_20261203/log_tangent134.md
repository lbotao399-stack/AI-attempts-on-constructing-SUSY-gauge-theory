# R134 — exact spatial-divergence price of the native fermionic logarithmic-tangent skew transport

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Human operator Renko6626, native Dot Astra lane `r134_log_tangent`, separate independent AI review requested. Input `263cdb18d963d7c885aa9789471cc038b4e68388`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same original gauge-periodic all-AP physical thermal trace, strict inner mass subpole, even cofinal N, β=4 log N, κ→1/8, (W\ge c/N). No Codex. This pays a particular genuine *nonuniform full Gaussian flip* contribution to the temporal diagonal active-band logarithmic tangent, not the whole diagonal, physical energy calibration, full H3, D10 or D06.

## 1. Exact weighted native Gaussian decomposition

Use the original all-slab transfer `all_slab_majorana_transfer.md` blob `e43f6139774cd87ca54f764fa8f9705667c8726c`, (4),(9),(11),(13),(14), native coherent source map `source_transfer_theorem.md` `75324f1cb1179284b54652d2eb2dc8f16e2087a5` (8),(18)–(24), R116 actual temporal kinetic diagonal `fermion_stress116.md` `9e596893d82c9b2b042393efe0a6ad689a0c2fde` (1),(4),(10), R117 `flip117.md` `2f262908c32852321d5754cd941755124641bc73` §§1–4 including the exact all-occupation raw linear conjugation Eq.(11), and R133 `diagonal_tangent133.md` `3107243a7e4332a9d8fe53f532a48e708c14ee72` (1),(3)–(7), `diagonal_hopping133.md` `b8d87a59afe562f2e565b9e4d03da6e9cf56af73` §1. Source E14 is `covariant_translation_stress_dec09.md` blob `c0622959cf28b586e86b71bf18abdea4ca146998` at `20c81a7a584bd7bbb7f075150311114b44cb6b7f`, (29),(30). The full physical intertwiner is unchanged: C=JJ*, k=K^1/2, X=kCk, Y=J*k, T=YY*. Here J is the actual Gaussian Cholesky factor of the positive site density, not a volume-uniform bounded conjugation. For a positive X eigenvector ψ_i, η_i=Yψ_i/√λ_i is the corresponding true T eigenvector. Work on full Fock before restricting invariant even sources to Gauss space.

Index the canonical Hermitian Majoranas by a=(x,s,c,α), with α=1,2, γ_a=c_k+c_k† or i(c_k−c_k†), and {γ_a,γ_b}=2δ_ab. In the held original spatial Gaussian at each U define S by

    C γ_a C^-1 = Σ_b S_ab γ_b,      S S^T=I.

Existence and transpose (not conjugate) orthogonality follow from the genuine native Gaussian structure and CAR, as R133. In particular (S^-1)_ab=S_ba, and the original R117 Eq.(11) gives S by a fixed onsite linear change from the two columns of conjugated c,c†. These columns include r B^-1, B^-1 A, B/r+r^-1 A† B^-1 A, A† B^-1; they contain at most one inverse B per path term and a bounded number of actual local A/B endpoint hops. This gives a volume-uniform path expansion directly, without invoking the norm of C^-1. Scalar spatial Wilson and determinant factors cancel in S. Put f_a=f_x for any real profile, F=diag(f_a) on this finite Majorana index space. The full weighted flip is Φ_f(C)=1/2 Σ_a f_a γ_a C γ_a. Its raw *left* relative factor D_f=Φ_f(C)C^-1 is

    D_f  = (1/2) Σ_ab (F S)_ab γ_a γ_b,
    D_f* = C^-1 Φ_f(C) = (1/2) Σ_ab (S F)_ab γ_a γ_b.              (1)

The second equality uses C^-1 γ_a C=(S^-1 γ)_a and reindexes the two Majoranas, retaining their order; no guessed adjoint algebra is used. Thus the exact Hermitian and skew raw pieces are

    B_f=(D_f+D_f*)/2=(1/4) Σ_ab (f_a+f_b)S_ab γ_aγ_b,
    U_f=(D_f−D_f*)/2=(1/4) Σ_ab (f_a−f_b)S_ab γ_aγ_b.              (2)

At a=b the skew term vanishes; B_f is the symmetric endpoint-weighted actual raw quadratic with its original scalar contraction. In particular U_f is exactly zero at constant f (the R133 commutation), but (2) is a new exact identity for arbitrary f. These are not independent positive matrix density perturbations. For nonconstant f, B_f need not commute C.

The original relative Hermitian site flip is h_f=J^-1 D_f J=J^-1 Φ_f(C)J^{-*}, exactly (R117 (6),(12)). Taking sym(P)=(P+P*)/2 gives

    h_f = H_f + R_f,
    H_f = sym(J^-1 B_f J),        R_f = sym(J^-1 U_f J).          (3)

Neither H_f nor R_f is an invented transfer tangent or literal coincident-path source. They are actual invariant relative-site operator addends, with h_f exactly the genuine separated original one-source operator. In particular the raw skew U_f does not generally disappear under the nonunitary J conjugation. The next step pays R_f in the physical spectral quadratic form rather than setting it to zero by assuming conjugation is unitary.

## 2. Genuine spatial edge-divergence current and one-leg anchored class

The pinned R117 `sandwich117.md` `e91501096e72978cbbaed5c09857360d7c7a5d45`, §§1–4, separately reviewed `sandwich_review117.md` `615a90896c0123fc50f5932cb826fd5c0d5b7884`, establishes the actual two-placement electric/relative-site hard f-sum for invariant anchored one-sided even rational words with boundedly many connected NB paths, fixed endpoint extras and fixed-polynomial-in-length multiplicities. Its R116 input `hessian_candidate116.md` `08adb4dee4839c4e14df91edc954df05e4445e87` §§3–4 and R113 `electric_fsum_lead113.md` `1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b` use the original all-spin physical thermal MGF and local moments, not an arbitrary transfer. We now verify the precise actual current class needed in (2).

Using R117 Eq.(11), expand each S_ab in concrete original signed adjoint paths w from x(a) to x(b), including boundedly many fixed local endpoint hops and a nonbacktracking inverse-B middle (or a local term only). Full site spin/color endpoint sums, with the corresponding raw Majorana factors, are understood for each given path. The coefficient of each length-l NB word is bounded by Cs^l, s≤.14, since B^-1=(1+5s²)/(1−s²)Σ_l s^l NB_l on the actual cofinal calendar. Fixed transforms between complex canonical and real Majorana indices have bounded coefficients; no free volume sum occurs per starting site. Every site-diagonal zero-hop term drops out of U_f. Under gauge changes the transport changes only at its two endpoints, and contraction with both full color Majorana vectors is gauge invariant. AP signs are retained inside transport; the scalar spatial profile is periodic.

For each stored positive spatial edge e=(z,i), head z+i, let Δ_e f=f_z−f_(z+i). On each directed path w, including wraps and extra local hops, exact endpoint telescoping gives

    f_x−f_y = Σ_e ε(w,e) Δ_e f,                                 (4)

where ε(w,e) counts forward traversals minus reverse traversals of that same stored link. Insert (4) into (2) to define the real-space raw bond current \(\widetilde G_e\) by summing all such actual path terms weighted by ε(w,e)/4. The path terms retain the actual order γ_a γ_b, their underlying one-leg S_ab, and all AP signs. If desired make the current skew individually, (G_e=(\widetilde G_e-\widetilde G_e^*)/2); since U_f is skew and f is real, this does not alter the sum. Thus exactly

    U_f = Σ_e Δ_e f G_e,         R_f = Σ_e Δ_e f R_e,
    R_e = sym(J^-1 G_e J).                                      (5)

Every G_e is an even invariant raw multiplier; no charged intermediate is projected separately. All sums converge in actual finite-volume Fock operator norm with uniform edge bounds. Indeed, for each recorded traversal of e, re-anchor by splitting the original path there (without altering its directed endpoint transport): a marked crossing inside the NB middle gives two NB legs directed outwards from opposite endpoints of e, after reversing the prefix. Their individual starts are now fixed, and the original coefficient s^l is unchanged; the central marked hop contributes only a fixed extra factor. For a mark in a bounded local endpoint extra, its position determines the original root within a fixed number of hops of e and leaves at most one NB leg. In both cases all endpoint extras are bounded and the entire raw path support lies in radius O(l+1) of e. Counting each occurrence separately costs at most l+O(1) and orientations cost a constant. The raw per-edge length-l tail is consequently O(poly(l)(5s)^l), including adjoints/reversed paths. This proof works on the original finite periodic torus, not by replacing a signed wrap with an infinite-volume path. Gauge invariance is retained by edge choice, marked position and length cutoff because they do not depend on color indices.

Apply the actual R117 reviewed revisit estimate after splitting at the marked crossing. The 13^maximum-visit factor for the full term is bounded by a fixed constant times the product of the corresponding factors of the two legs (and of fixed endpoint extras), so the q=.144 weighted partition bound remains finite. At cutoff L=floor(1.1β), original uncut NB middle visits a stored edge at intervals ≥4; hence max degree ≤l/4+O(1), total degree ≤l+O(1), exactly the R117 inverse-electric MGF conditions. Adjoints reverse the path preserving its visit counts. Polynomial-in-length factors and the possible marked position are absorbed by the strict s≤.14<s_1=.142<q=.144 margin. Thus the two anchored commutator rows of R117 apply uniformly to each R_e^L obtained from G_e by truncating original NB total length ≤L *before* J conjugation and Hermitian symmetrization. The J-relative sup norm of the omitted tail is bounded by polyβ .7^L, using the fixed-degree CAR relative conjugation from R117 and the per-edge anchored path count. As in that reviewed theorem, no naked inverse K is applied to the exact untruncated G_e. The total squared omitted tail is O(polyβ N^-3-δ) **per anchor**, with fixed δ>0; no spatial volume factor is introduced by re-anchoring.

For any normalized real spatial profile φ, let R_i(φ)=Σ_z φ_z R_(z,i). The actual positive T trace for this Hermitian relative operator has finite-step f-sum

    E(R)=Z^-1 Tr(T^N R²)−Z^-1 Tr(T^(N−1) R T R),   Z=Tr T^N.

R116/R117 give E(R_i^L(φ))≤polyβ||φ||², (and ordinary hard clock self bound). For the exact remainder, E(R_i−R_i^L) is at most twice its equal-clock second moment; full transverse normalized sine/cosine Parseval bounds the sum of those moments by the per-edge sup tail squared. Positivity and triangle in this spectral quadratic form give, at any W≥c/N and for each i, with ∑ denoting the real-profile sum in the soft spatial cube,

    V_s^-1 Σ_(|p|≤C W,real) E(R_i(φ_p))
                    ≤ polyβ [W³+N^-3-δ] ≤ polyβ W³ .            (6)

This is the same actual physical T trace and scalar mass-by-mass normalization, not the compressed gauge law. If the admitted mass is averaged, put that average outside the nonnegative energies and center each mass separately as in the original source convention.

## 3. Pay this channel in the original strict logarithmic-tangent norm

For paired normalized real profile cos/sin at p, each Δ_i is a 2×2 scalar matrix with norm |1−exp(i p_i)|≤|p_i|. The actual R127/R133 spatial Hτ* average is a bounded translation polynomial, so including it preserves this statement and a fixed bound on profiles. By linearity (5), triangle/Cauchy–Schwarz over the 3 i components and 2 real profiles, and (6),

    V_s^-1 Σ_(|p|≤C W,real) E(R_f) ≤ C W² polyβ W³ = polyβ W⁵.   (7)

It is important that the edge currents in (5) are independent of p. Merely estimating each raw path weight by |f_x−f_y|≤|p|l pointwise and then applying Parseval to a p-dependent omitted tail would not prove (7). Telescoping before truncating gives the exact same p-independent currents for both retained and omitted terms.

For a strict thermal pair q=e^-h ∈(0,1), p_i=λ_i^N/Z with λ_i>λ_j, the coefficient of |R_ji|² in E(R) is p_i(1−q)(1−q^(N−1)); the common R127 strict DC measure dD_R coefficient is p_i(1−q^N)(1+q)/(1−q). Ties make no derivative contribution. With σ=sinh h=(1−q²)/(2q), for 0<h≤H0 fixed the ratio of σ² dD_R to that E measure is exactly

    [(1+q)^3/(4q²)] [(1−q^N)/(1−q^(N−1))] ≤ 4 exp(2 H0),        (8)

because N≥2 and 1−q^N≤2(1−q^(N−1)). Thus (7) controls the entire 0<h≤H0 derivative-weighted R127 soft thermal norm by polyβ W⁵, before the further K_W≤1 price. This is an actual positive physical f-sum on a new, explicitly derived part of the original source, not an assumed low spectral density or a hypothesis on a fabricated transfer.

By the exact X↔T eigenbasis identification, the flip term in R133 intrinsic A_f (1) is precisely −cosh(h/2) h_f,ji/(2r). Replacing h_f by H_f from (3) now has squared error ≤polyβ W⁵ in the R127 norm of σ A, since cosh(h/2) bounded on this interval and r cofinally bounded above/below. It is therefore already paid against the R130 budget W² B0, B0=W³+W N^-γ, γ=.001695952274766236 (`reverse_gate130.md` `bb4e1890ae2722e526f450ccc87bf512fe5fa3f3`). It also pays the corresponding replacement in R133's actual stabilized L_f, since the factor sinh(h)/h in (5) of R133 is bounded above/below on the same interval; no strong log derivative or locality of log X is needed. This only replaces entries in the genuine noncontact strict thermal norm; the original coincident-clock insertion contacts remain those already audited in R116/R117/R127, not products of H_f pretending to be the original local path source. The same bound holds on every subband including h~W and the actual R127 active interval.

**Result and remaining wall.** In the temporal diagonal active-band debt, the complete actual canonical weighted flip may now be replaced (up to the paid W⁵ squared norm) by the explicitly raw Hermitian endpoint-averaged one-leg mark (H_f=\operatorname{sym}(J^{-1}(D_f+D_f^*)J/2)). The physical skew transport, absent only at uniform f in R133, has an exact discrete divergence across actual spatial paths and is now paid on the finite physical soft grid. No claim that H_f itself is a spatial divergence, conserved, local physical Hamiltonian, or has smaller thermal low h entries. The full gauge/Haar/fermion combination still needs an estimate for the remaining strict physical logarithmic tangent and true low h∼W spectral weight. No new G, route, score or milestone closure.

## Verification scope

Companion `LogTangent134.lean` proves finite endpoint split, exact path telescope, pair-weight ratio and uniform active-band price inequalities; `verify_log_tangent134.py` checks immutable original and reviewed source pins, complete exact finite Gaussian CAR weighted ordered flip/adjoint, endpoint split and J relative Hermiticity, actual wrapped signed noncommuting adjoint path re-anchoring, and exact strict pair ratios. These checks do not formalize the analytic R117 transfer supplier or the continuum estimate.

Native author replay (strict Lean 4.36/mathlib, actual commands):

```sh
ROOT="$PWD"; cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/r134_research/LogTangent134.lean"
cd "$ROOT"; python3 -I -B r134_research/verify_log_tangent134.py
```

The initial Lean run failed only from an unnecessary `ring` after `simp` had already closed the path telescope; removing that redundant tactic gave exit 0, all seven printed declarations using only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`. The unchanged exact Python checker exited 0: 13 immutable source pins; 9 complete native Gaussian Cholesky fixtures, 54 linear CAR checks, 27 weighted Gaussian source profiles, exact ordered adjoint/symmetric/skew/J-relative bond identities, 17 nonzero-skew/nonunitary countercontrols, 384 signed AP inverse-edge checks and 284,928 actual starting-rooted/independently edge-reanchored nonbacktracking transport records of lengths 1–4, 30 exact thermal ratio and 30 price checks, 16 active budget checks. Independent analytical/source review is separate from this author replay.
