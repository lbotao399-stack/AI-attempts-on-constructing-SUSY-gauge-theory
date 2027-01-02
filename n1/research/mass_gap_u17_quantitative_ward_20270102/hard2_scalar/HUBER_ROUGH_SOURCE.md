# Huber curvature source: matching the actual first-compound rough reserve and contracting its physical input weight

Use the exact compound hard2 + ordinary soft geometry, not a different cutoff family. Original source packet145 rough-seed Lemma10.3, its Cor10.4, the same actual selected C_I in COMPOUND_QUADRATIC_SOURCE and complete unchanged-law pre-price in COMPOUND_TILT_OCCUPIED_PREPRICE. This replaces the preceding overly strong quadratic source on rough configurations by a convex, exactly threshold-equivalent source. It is a deterministic and component-level repair, not a proof of the complete normalized massless moment.

## 1. Actual threshold and exact scale transfer

For t>0 and r≥0 define
  H_t(r)=r² (0≤r≤t),  H_t(r)=2tr−t² (r≥t).
It is nonnegative, convex, increasing, satisfies H_t(0)=0, and
  min(r²,tr) ≤ H_t(r) ≤ min(r²,2tr).
Its threshold at T=at, a>0 is EXACTLY H_t(T)=t² h(a), h(a)=a² for a≤1 and 2a−1 otherwise. Thus r≥T implies H_t(r)≥t²h(a), and a fixed roster of m true witnessed faces costs m t² h(a) even when one or more faces are genuinely rough. This is the same original delayed scale y t²=S_y² (up to chosen fixed scale normalizations), not a weaker vanishing source threshold.

For λ≥1, H_t(λr)≤λ²H_t(r); moreover H_t(λr)≥λH_t(r) by convexity. For 0≤λ≤1 reverse these two one-sided scaling bounds. Exact cross-scale identity:
  H_t(λr)=λ² H_(t/λ)(r), λ>0.
For thresholds t_i,t_o, H_(t_i)(r)≤max(1,t_i/t_o) H_(t_o)(r), since increasing t raises H_t and the derivative ∂_tH_t/H_t≤1/t when r>t, with derivative zero when r≤t. Equivalently prove directly from the piecewise formula. In particular
  H_(t_i)(ρr) ≤ ρ max(ρ,t_i/t_o) H_(t_o)(r), 0<ρ≤1,
and equality of scales t_i=t_o gives contraction coefficient ρ, not ρ² in the large-r regime.

For a block row `v_i = Σ_j M_ij k_j` let b_ij=||M_ij|| and row bound Σ_j b_ij≤ρ≤1. By triangle monotonicity, convexity with a missing mass at 0 (or divide by ρ), and the preceding cross-scale relation,
  Σ_i w_i H_(t_i)(|v_i|)
    ≤ Σ_j w'_j H_(t_o)(|k_j|),
  w'_j=max(ρ,t_i/t_o) Σ_i w_i b_ij,
  Σ_j w'_j≤ρ max(ρ,t_i/t_o) Σ_i w_i.                         (1)
Here t_i is a common input scale, not an index-dependent weight. If actual thresholds differ by a fixed ratio, this factor remains Cρ. For actual t_i=g_i S_(y_i), t_o=g_o S_(y_o), retain their literal quotient; no all-depth uniform ratio or fixed coupling change is inferred. At the original fixed first ordinary L the running thresholds and their ratio are known finite constants; to claim contraction for varying L one must use the original same-history bounds on that actual quotient. The exact row support and column cap give sup w'≤max(ρ,t_i/t_o) C_L sup w; no volume-sized cost. For local rows of sum R not ≤1 use factor max(1,R)max(1,t_i/t_o) times the actual row sums, by the same convex and scaling argument.

The inequality
  H_t(|x+y|)≤(1+ε)H_t(|x|)+(1+1/ε)H_t(|y|)                 (2)
follows from convexity with proportions 1/(1+ε), ε/(1+ε) and upper quadratic scaling. It works for normed vectors and held offsets at every actual finite chart, including zero.

## 2. Literal hard-two four-tile curvature transfer before the compound

The exact nonabelian group tile decomposition on the stipulated SU(2) hard-two tree gives r(V_q)≤Σ_(f in tile(q)) r_f, where each tile has four actual fine plaquettes with prescribed frame conjugations preserving r; no statistical independence. By convexity and quadratic scaling,
  H_t(r(V_q)) ≤ 4 Σ_(f in tile(q)) H_t(r_f).
For distinct V_q this actual tiling has disjoint fine faces (fixed physical period and orientation). Thus an arbitrary fixed nonnegative source roster w_q becomes a fine weight w_f=4w_q on those tiles, zero elsewhere:
  Σ_q w_q H_t(r(V_q)) ≤ Σ_f w_f H_t(r_f),
  Σ_f w_f = 16Σ_q w_q, sup w_f≤4 sup w_q.                    (3)
Repeated periodic physical reads are combined before (3); use literal distinct physical plaquettes, not repeated oriented aliases. If a smaller exceptional period identifies such faces, sum actual repeated weights and use the original fixed multiplicity bound instead. No support leaves the true tile. The fixed factor is paid before choosing source amplitude θ. Threshold at r(V_q)≥T still implies H_t(r(V_q))≥h(T/t)t²; fine source exponential upper bound via (3) therefore retains the full threshold.

## 3. Actual protected active reads: same-law fluctuation plus Huber mean

Use the exact actual affine read B_q a+d_q in the actual normalized comparison law C_I / Re z, with ā the actual own-window mean. For ξ=a−ā, m_q=B_q ā+d_q, (2) gives
  H_t(|B_q a+d_q|) ≤ (1+ε)H_t(|m_q|)
                     +(1+1/ε)|B_q ξ|².
The actual group chord and affine read differ on the genuine protected complete numerical chart by O_L(t²) in the metric supplied by Cor10.4. Apply (2) once more to this error and keep the explicit O(z θ t⁴ Σw) reserve, with ε fixed before the coupling delay. No Taylor bound is applied on arbitrary rough held reads. Hence the extra same-law Hölder L2 moment of exp[(z θ/2)Σ w H_t(actual chord)] on a genuinely regular active read is bounded by the product of:
- the centered quadratic determinant price exp(C_{L,ε} θΣ w) in the original C_I from COMPOUND_QUADRATIC_SOURCE, with the original true complete marginal and sup w small;
- the deterministic mean price exp[(Re z θ/2)(1+ε)^2 Σ w H_t(|m_q|)] (plus explicit protected Taylor error).
COMPOUND_TILT_OCCUPIED_PREPRICE keeps all original occupied/ratio roles at the same original C_I and one normalized real law. This is the SAME Holder 8/8/4/2 estimate; do not shift covariance or multiply separate local probabilities.

For ideal actual supplied fine mean M_h M_sf k of packet145, apply (1) with ρ≤C_J L^-2. For original own-window mean error e_q=m_q−(M k)_q, (2) keeps the extra explicit H_t(|e_q|)≤|e_q|². On actual remote all-good same-copy charts with the original required native (10.29) row receipts, e is O(poly(b)t² + poly(b)t exp(−cr)); at fixed L the delayed error cost z t⁴ poly(b)² is bounded (indeed vanishes). The exact primary source is the original registered own-window mean; ideal mean relation is a separate genuine input, not a substitution for C_I. On rough/unprotected held data no such e bound is inferred.

## 4. Actual mandatory rough seed energy: why linear clipping is the right exponent

On the literal fine Wilson startup, packet145 Lemma10.3 §2 provides the original direct fine row splitting with fine chord r_f, coefficient c_d>0, and actual deterministic clipped carried row v_f=M^Wbar_R v_0 (fine part). For r_f≤t the direct positive square is |sqrt(c_d) k_f−v_f|² (with the original fixed row normalization, any overall fixed factor accounted once). For r_f>t the original CLIPPED direct positive source is at least (3/4)b_f t r_f with fixed b_f>0 before paying the other negative losses. Denote this original positive direct portion D_f. Its two regimes give the pointwise source estimate
  H_t(r_f) ≤ C_ε D_f + (1+ε)² H_t(|v_f|/sqrt(c_d))           (4)
on the small branch. The native Lie/quaternion vector k_f has |k_f|²=r_f²(1−r_f²/4), not r_f². Thus for r_f≤t and actual delay chosen so (1−t²/4)^−1≤1+ε, quadratic scaling yields H_t(r_f)≤(1+ε)H_t(|k_f|). Now apply (2) to x=v_f/sqrt(c_d), y=k_f−x, H_t(|y|)≤|y|², and retain the additional 1+ε factor; on the large branch drop the second term and use H_t(r_f)≤2tr_f≤[8/(3b_f)]D_f. Fixed constants combine both. This is a literal statement about that extracted direct positive source; it is NOT a bound by an unmarked partition ratio or a pointwise Pfaffian estimate.

If actual w_f≤w0, the cost exp[(Re z θ/2) Σ w_f H_t(r_f)] can therefore be debited against the SAME direct positive source by reducing its coefficient by at most C_ε θ w0 (choose tiny θ). For the true mandatory seed energy factor, this debit must be taken BEFORE Lemma10.3 absorption, not multiplied as a second independent positive rare factor. In particular the original proof on r_f>t has a strictly positive coefficient after the failed retained selector losses O(L^-2) and mismatch losses, and the huge-input loss C_L t² b^4 m_large is small against t t_large after delay. On r_f∈[δ_fine t,t], the original |v_f|≤C_J L^-2 t yields a genuinely positive seed square bounded below by c t² after choosing L. Reducing the direct portion by a sufficiently small fixed relative amount preserves a positive fixed fraction in those proofs, with the same choice order L then W0 then coupling delay and source θ fixed appropriately. All output flag comparisons, negative loss terms, and exact shared sample tags remain unchanged. This is a spare-constant repair of the primary energy estimate, not a claim that every fixed θ is admissible. The actual final reserve still pays each true owner/packet once, never a repeated mark or an independent event. On an active regular Gaussian square the price instead comes from §3; do not extract the same square twice.

The remaining term of (4) is deterministic in the actual carried output curvature during this first compound integration. Here v_f=M^Wbar_R v0, with actual fixed transported/truncated row sup ≤C_J L^-2, while v0 comprises the direct clipped coarse vector and actual retained secondary transport. For the direct coarse vector the radial clip never enlarges its norm. For the retained secondary actual vector, use its literal exponentially weighted transported coarse row (and selector zero when absent), whose norm is bounded by its fixed absolute row sum against the coarse physical chords. This has a finite fixed row cap; it does not require phase alignment and cannot discard the true support. Apply convex row argument (1) and the bounded-row generalization after dividing by sqrt(c_d). Thus this remaining deterministic Huber carried mean can be pushed to the output physical coarse chord roster, with weight total ≤C_J' L^-2 max(1,t_i/t_o) times original fine source mass, provided the actual supplied fine row/secondary row bounds have constants fixed before L. For fixed first L use exactly its registered constants; no unproved uniformly sharp column cap as L varies. Source supports must keep the actual complete transported row footprint or a single common deterministic dominating kernel; no independence between fine/read owners.

## 5. What this pays and what is still absent

Unlike the arbitrary quadratic exponent, H_t on a genuinely large fine face is precisely of order t r_f, the native rough owner reserve. The above split therefore identifies a source that can be paid at the same stage in the direct positive mandatory energy estimate and which retains the original threshold rare strength. For actual held fine faces inside an energy portion use (4); for active regular fine faces use the same-law centered Gaussian moment; physical intermediate V source first goes through exact tile (3). Exhaustiveness requires registering for every literal source face the actual unique selected active vs held/direct-energy allocation (including annulus/guard and all defective rows), retaining each required tag and its full nonlog scalar weight. A held face not covered by the true mandatory energy direct portion cannot be paid by assertion. On a source attached to multiple components join its actual complete read support before the one-law pre-price. Aggregate fluctuation costs are trace-local Σw; the actual mean weight contract is deterministic only where supplied, and all own-window/held exceptions remain explicit.

The original root assignment sum, true all-family ratio/owner cap and actual same physical scalar normalization still have to preserve this new source. The above proves neither a normalized complete massless Huber moment nor an all-depth curvature bound; it does not presume physical Pfaffian independence or a positive mass gap. The advantage over the quadratic source is an exact genuine rough compatible exponent and transfer rule, not a new score point.

## 6. Huber relative mask on the original weak hard-two fiber, including decaying weights

Use literal WEAK_MASK_RELATIVE joint true free-relative-link fluctuation source at fixed original admitted weak V and same convolution cutoff:
  E_V exp(s y Σ_(e∈J) |ξ_e|²)≤C_*^{|J|}
for every fixed roster J of distinct true free links, fixed small s, uniform in period and J. This is the actual normalized positive conditional gauge fiber; it is not an independent product over links. For any fixed weights 0≤a_e≤1, including exponentially decaying weights with support whole finite period, convexity gives pointwise
  exp(s y a_e|ξ_e|²)≤(1−a_e)+a_e exp(s y|ξ_e|²).
Multiply and expand over subsets J of actual distinct coordinates, then use the genuine joint bound to get exactly
  E_V exp(s y Σ_e a_e|ξ_e|²)
    ≤ ∏_e [1−a_e+C_*a_e]
    ≤ exp[(C_*−1) Σ_e a_e].                                  (5)
This weighted extension is essential: charging one constant per nonzero exponential tail read would leak whole volume. No independence, full-volume support cardinality or arbitrary new fugacity source enters. Actual weights are deterministic at fixed V and fixed witness roster; for use at subsequent outer integration they remain fixed independently of the fluctuating actual field.

The physical chord triangle at fixed retained V gives
  r_f(A,V)≤r_f(A_*(V),V)+C Σ_(e∈J_f) |ξ_e|,
with the same original relative hard-tree convention, fixed crossings and actual free stencils (bounded row and column incidence). Apply (2) and H_t≤r²:
  Σ_f w_f H_t(r_f(A,V))
    ≤(1+ε)Σ_f w_f H_t(r_f(A_*,V))
       + C_ε Σ_e W_e |ξ_e|² ,
  W_e=Σ_(f:e∈J_f) w_f.
Then sup W≤D_inc sup w and Σ W≤D_row Σw with actual bounded incident free link counts. Choose α>0 so α Re z C_ε sup W≤s y (same y,z comparison as WEAK_MASK_RELATIVE); put a_e=α Re z C_ε W_e/(s y) in (5). Exact relative Huber mask on this same real positive conditional hard-two fiber:
  ρ_H^(α,w)(V)/ρ(V)
    ≤ exp(C_{L,ε} α Σw)
       exp[α z(1+ε) Σ_f w_f H_t(r_f(A_*(V),V))].             (6)
Here at real positive z the original ratio is exactly the expectation of the stated exponential; constants retain the finite z/y upper. No independent division by a new microscopic normalizer or relative massless Pfaffian is made.

The actual stationary mean map of WEAK_MASK_RELATIVE (7) gives r_f(A_*)≤Σ_q B_fq r_q(V) with fixed uniformly exponentially decaying nonnegative kernel B and row sum R<∞. Apply bounded-row convex transfer (1), with R restored if above one, and fixed thresholds t,t_o:
  Σ_f w_f H_t(r_f(A_*))
     ≤ Σ_q W'_q H_(t_o)(r_q(V)),
  W'_q= C_(R,t/t_o) Σ_f w_f B_fq.                            (7)
Its weight mass is O(Σw) and sup O(sup w), retaining the complete exponential tail with no volume price. For the next compound, (3) and §3–4 supply the corresponding local mechanism on actual active/held source portions. In particular if F is a fixed witness roster of m distinct fine faces all exceeding T on the actual field, taking w_f=1_F yields its entire mark event bound by the exact Chernoff threshold |F| H_t(T), times the true conditional factor (6)–(7). Integrate against the same original positive massless Pfaffian companion coefficient P(C,V), which is held in this HARD-two conditional fiber. This reduces the remaining mean-dominated cost to the localized Huber retained curvature source, rather than an excessive rough quadratic exponent. For signed mixed word use the earlier complete-pair square domination on its actual separated physical slots; both positive companions carry the same restriction. No reflection positivity or inverse massless Pfaffian is used.

A global physical normalized Huber moment remains contingent on the actual occupied first/next compound root sum and common scalar normalization. Equation (6) is an actual relative conditional inequality on the original weak chart; nonweak retained V must use the original rough source allocation, not this stationary chart. No whole T14/T25/score claim.
