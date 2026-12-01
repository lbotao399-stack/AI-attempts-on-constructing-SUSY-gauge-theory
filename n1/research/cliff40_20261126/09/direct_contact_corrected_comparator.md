# All-compact deterministic contact comparator and supported reference fee

Issue #143 / cliff40-09 / C15 Wilson–Majorana, same pinned PR208 head `e11dc2dcdaae9292297f64fbe384396f70ed06b2`; separate continuation of direct_reference_contact_obstruction.md. Human owner Renko6626, OpenAI ChatGPT Dot RenkoC137 (Astra algebra subagent). No GH write; same bounded file scope. Original W5 direct physical kernel, C matrices, physical source radii/labels, signed denominator and actual normalized gauge law are unchanged. **This is a comparator, not a proposed new physical kernel or the fixed W4 perfect family.**

## 1. Exact all-compact comparator with no physical D_W inverse

Use actual deterministic coarse V lift U# and within-cell Q0 of prior coarse_lift_reference.md (5), aligned original thermal seam. For 0<a≤1 define purely deterministic
    M_a=D_W(U#(V),m)+a Q0ᵀ Q0,
    D_a=L a(I−a Q0 M_a^{-1} Q0ᵀ).                              (1)
Set a=2/(L−1) (a=1 when L=3), d=(1−a)/(L a)=(L−3)/(2L). D_1=D# actual original reference; D_a is a new mathematical comparator only. At flat V=I and L=3^j, its covariance contact is 1/(L a)=(1−1/L)/2, so it matches the exact repeated-ratio-three *free finite-depth orbit* on the actual thermal grid at m=0, by the same alias identity as in the preceding note. It does NOT equal the fixed continuum W4 D_{0,z}, nor identify curved repeated-Q transports with this lift.

For all compact V, actual W5 odd_ratio_and_complex_tube.md (8) gives C_L=L³(L²−1)/8, with Re D_W=m I+W_f, W_f energy half gradient. For either precision 1 or a=2/(L−1), the bound a≥1/(2C_L)=4/[L³(L²−1)] holds. Consequently the precise original signed bare window |m|≤γ=2/[L³(L²−1)] yields
    Re M_a≥γ I, ||M_a^{-1}||≤1/γ, ||M_a||<10.                  (2)
At m=0 gap ≥2γ. This is the same original all-compact Poincare proof (8),(11),(12), not an assumed gap of a later effective interaction. Both M_a,M_1 invertible even at a zero of the physical unpinned D_W. Q0 is the real normalized cell coisometry. C-skew and quaternionic reality hold exactly for D_a (same C-compatible Q and the original Wilson C relation, real scalar a).

Set K_s=Q0 M_s^{-1} Q0ᵀ for s=1,a. The two orientations of the resolvent identity give
    K_a−K_1=(1−a)K_1 K_a=(1−a)K_a K_1.
Thus by expanding in the displayed order,
    (I+d D_1)D_a = D_1,  D_a(I+d D_1)=D_1,
    D_1−D_a=d D_1 D_a=d D_a D_1,                               (3)
    (I+d D_1)^{-1}=I−d D_a.
This exact identity does not divide by either potentially singular D_a or D_1. At m=0 one can alternatively use accretivity to see I+dD_1 invertible; (3) proves it on the full signed bare window. The pure retained polynomial
    E_diff=−χᵀ C_c(D_1−D_a)χ/2
has no H-charged variables. Thus replacing extracted D# by D_a re-expresses the same **actual** complete numerator as exp(−χᵀ C_c D_a χ/2) exp(E_diff) times the former residual factor, i.e. multiplies only that residual factor by exp(E_diff). The original numerator, physical-zero denominator and all scalar Pf/measure remain unchanged, preserving every other source contact. No comparator Gaussian integration is performed, no fresh normalizer is introduced.

## 2. Same all-compact next pin lower

At m=0, solve ψ=M_a^{-1} a Q0ᵀ v, q=Q0 ψ, δ=v−q. Then Re⟨ψ,M_a ψ⟩=a Re⟨q,v⟩, hence
    Re⟨v,D_a v⟩=L(a||δ||²+E_W(ψ)).
The exact coarse straight-path energy comparison of coarse_lift_reference.md §5 applies unchanged to this ψ: Σ_b||v_X−V_b v_Y||² ≤32||δ||²+4L² E_W(ψ). Since 4L² a≥32 (L²≥4(L−1)), both D_a and physical D_1 satisfy
    Re D_a(V,0) ≥ W_c(V)/(2L)
at every compact V and every volume. The same actual next pin Q' at ratio L'≥3 gives γ'=min(1,1/(4L C_{L'})) with Re(D_a(V,0)+Q'ᵀQ')≥γ'I. At |m|≤γ, the exact signed-mass resolvent estimate from (2) is
    ||D_a(m)−D_a(0)|| ≤ L a²|m|/(2γ²) ≤ L |m|/(2γ²).
Hence the prior sufficient window |m|≤min(γ,γ'γ²/L) leaves ≥γ'/2. This says nothing about the actual generated D_out being close to D_a. The reference fee in (3) is non-small: preceding direct_reference_contact_obstruction.md §2 (2)/(5) implies ||D_1−D_a||≥d/4 on the same flat high legal thermal p for L=3^j≥9 (||S_1||,||S_rep||≤2). This is why (3) is a reference bookkeeping identity, not a small perturbation argument.

## 3. Uniform fixed-stage deterministic native locality (including the whole fee)

Both (1) operators have explicit **gauge determining** local words, not only endpoint decay. Work at the pinned original W5 open_covariance_supplier.md and odd_ratio_and_complex_tube.md (14)–(20). For s∈{1,a}, T_s=I−γ M_s/100. On all compact V, (2) gives ||T_s||≤1−γ²/200. Use the original oriented SO(3,C) gauge increments for coarse V; U# changes only at lifted boundary links, no gauge drift of Q0. The Wilson perturbation ≤8ε when each coarse oriented link changes ≤ε; conservative original ε≤γ/(32L) is sufficient for ||T_s(z)||≤ρ=1−γ²/400, both s (difference bound from original (15) actually stronger because Q0 fixed). Thus
    M_s^{-1}=(γ/100) Σ_{k≥0} T_s^k
in the simultaneous uniform holomorphic tube, every ordered coarse link derivative as in W5 (2),(3). No derivative of any mask/predictor branch and no assumption of a globally smooth mean predictor. The lift is deterministic on all compact V, with coefficient reads only coarse boundary links whose fine representatives enter these words. Both reverse links and original AP signs retained. Denoting original ordered derivative max order r, direction power q, s0=γ/(64L), define
    F_r(R) = Σ_{j=0}^r (2j/s0)^j (1+R)^{qj}/j!,
with j=0 term one. The actual adjoint norm of directions is twice original Lie algebra norm. A coefficient with complete support of diameter ≤R measured in native fine separations between embedded coarse endpoints has its original anchored jet bound by F_r(R) times uniform coefficient majorant: use the W5 (15)–(17) individual radii s0/[2j t (1+R)^q] in ordered variables. If actual directions are on coarse lattice, sep_coarse≤sep_fine under matching embedding, so this is conservative. Any point of complete support can be the anchor, not just first box. This uses the original fixed stage t, r and power. No assertion of uniform changing-L parameters.

Use original native spatial cover basis B≥2L, all periods and boxes as in W5 open supplier (5)–(9), and original positive cover exponent w. Write b=floor((2B+1)/(4L)), 2Lb≤B. We price pure retained exponent quadratic coefficients with original max radius h (or its actual fixed finite upper bound), all 12 spin-colour indices. Every entry of C_c Q0 T_s^k Q0ᵀ is at most ρ^k (operator unitary norm for C and real Q0 coisometry); group by actual coefficient before supremum, use triangle only between differently supported labels. Factors L s²γ/100≤Lγ/100. The scalar local term Ls I has sitewise coefficient sum ≤144 L h², a conservative bound not splitting C. The scalar local difference term can itself be kept exact L(1−a) I.

**Near k<b.** Instead of declaring one whole B-box per near term, take each pair of retained centres X,Y (Y reached by a path of k cell steps), each actual matrix entry of Q0 T_s^k Q0ᵀ, and the complete support containing all potential fine link reads for that entry. This coefficient with fixed X is LocalOn the native ball of radius 2L(k+1) centred at embedded root X: T_s propagates at most one cell, Q0 endpoints inside their cells, the original coarse boundary V read has endpoints embedded in these or adjacent actually visited cells. Triangle geometry gives the indicated conservative radius, ≤B for k<b. One native B-ball covers it. There are at most (2k+1)^4 endpoint Y, and for any hit o at most (4L(k+1)+1)^4 possible roots X, even with wrap on torus. All determining coarse reads and retained coordinates included, not merely endpoint distance. Native support diameter ≤4L(k+1). Thus the complete near rooted coefficient/jet price satisfies
    Near ≤ 144 h² Lγ/100 · e^w Σ_{k≥0} ρ^k (2k+1)^4
                           (4L(k+1)+1)^4 F_r(4L(k+1)).        (4)
The infinite scalar majorant is finite, independent B and period, at fixed L,w,r,q,t. This covers coarse-valued labelled supports embedded in native fine geometry; if native support is already coarse, the same inflated bounds suffice. The retained source is pure H-trivial; no need to read fine gauge variables that are absent from the deterministic function.

**Far k=nb+ℓ, n≥1, ℓ<b.** Use original spatial projections and full box collars Z_j of rank ≤d_B=12(2Lb)^4; include complete determining coarse bond endpoints and retained centers within the collars (or pad a single fixed number of cell widths if the endpoint convention at box boundaries requires it). To avoid any borderline support use enlarged fine radius ≤2B for each collar, covered by ≤81 original B-balls as in coarse_lift_reference.md §3. Adjacent covering collars have common sites, and full read union connected, so cover price ≤exp(81w(n+2)), diameter ≤4B(n+2). For a hit o at any word position, at most (4B+1)^4 centers; there are n+2 positions. For each fixed center and position, box enumeration in both directions costs ≤81^{n+1} (same actual W5 geometry). The Q0-projected endpoint rank ≤d_B and complete coefficient sum ≤d_B² L h² γ/100 ρ^{nb+ℓ}; use uniform per-entry bound BEFORE summation. Therefore
    Far ≤ L h² γ/100 · 81 b d_B² (4B+1)^4 exp(162w)
              Σ_{n≥1} (n+2) [81 exp(81w) ρ^b]^n
                        F_r(4B(n+2)).                         (5)
At fixed L,w,r,q,h, define q_B=81exp(81w)ρ^b. For all sufficiently large actual B, q_B≤1/2; no hidden radius change. For such B, F_r(4B(n+2))≤C_r(1+4B)^{qr}(n+2)^{qr}; exact finite constants from W5 jet sum. Thus Far ≤poly_{L,w,r,q,h}(B) q_B, which tends to zero as B→∞ and admits a finite B-independent upper bound on all B satisfying q_B≤1/2. Native covers and calibration slack cannot be spent twice: (4),(5) use the original price w; if an outgoing exponent needs w+δ, evaluate this same bound at w+δ (with required larger late B). All original geometry and calendar choice order remain necessary.

Together (4),(5) plus local term give an explicit O_{fixed L,w,r,q,h}(1) complete native rooted price for D_1 and D_a, hence twice that bound for the exact deterministic fee E_diff by subtracting supported coefficients in the unprojected even algebra. The estimate is coefficient-sup before sum, includes actual coarse ordered derivatives and support; it is not a conditional integration or a bound for arbitrary generated input. For degree grading, only physical retained degree2 is present, so strong degree-sum-before-root-max is the same. Local support inflation is solely deterministic lift geometry, not a hidden changing forest. Actual q_B and choice order need rechecked as L changes, so no uniform actual all-scale bound inferred.

## 4. Scope

Equation (3) gives a genuine non-small deterministic reference-change fee with finite uniform *fixed-stage* native support price and same next-pin lower. This corrects literal covariance contact mismatch between the direct and repeated kernels, while retaining exact physical direct integration. It matches the repeated free finite-depth orbit at flat, not W4 invariant D_{μ,z}; neither curved equivalence to repeated actual kernels nor a W4 gauge-background extension has been proved. It cannot be called small irrelevant activity (strict flat lower above). To use W5 original Eq41 with the fixed W4 family would still require a separately admitted complete reference difference (including the repeated-orbit residual and its curved gauge comparison), or a justified new reference family on the same trajectory. No proof of actual conditional source mixing, #145 transport, full generated W closure, #143/#144, mass tuning or score update.

## 5. Executed verification and independent scope

Isolated Lean 4.36.0 / Mathlib 4.36.0: `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean ../../cliff40-09/DirectContactComparator.lean`, exit 0, no warnings. Six declarations pin_weight, energy_comparator, contact_d, scalar_mass_fee have only standard propext/Classical.choice/Quot.sound, fee_relation and corrected_inverse only propext. No sorryAx. Formal finite scalar and ring algebra, not a complete Lean proof of the native analyticity/geometry.

`python3 -I -B -u cliff40-09/verify_direct_contact_comparator.py`, exit 0. 320 exact rational non-selfadjoint matrix examples of resolvent/Schur/contact correction and two-sided inverse, including 48 singular unpinned and singular Schur cases (subsets), and 1000 rational pin/energy/geometry fixtures. No floating-point arithmetic or physical gauge simulation.

Independent fresh_scope_audit AI mathematics PASS: actual all-compact signed gap and unpinned-singular identity, next pin energy comparison, physical unchanged numerator/Pf/source factors, complete determining gauge supports and native near/far coefficient-sup-before-sum locality price. Required exact wording that only the former residual factor is multiplied by exp(E_diff), not the original numerator; implemented. Independent final replay all six Lean declarations (standard/subsets, no warnings/sorryAx) and exact Python 320+1000 passed exit 0. Internal AI review, not external human refereeing.
