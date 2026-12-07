# B02/X3: mixed singular minors of the same finite-rank mass insertion

The [positive local-mass insertion](b02_fixed_rank_positive_local_mass_0542.md) also controls the mixed exact-zero-mode strata for fixed higher-degree sources. In particular, six rows no longer require a separate singular inverse-moment estimate if the original insertion rate is proved. This is an algebraic bound in the original measure, not an estimate of that rate.

Use the rounded F_s from the previous note, P with all spin and color on the fixed local source support, and T=F_s P F_s. Keep m fixed in (0,1). Let ρ=Z_{m,T}/Z₀−1, where Z_{m,T} uses the one positive Pfaffian insertion in the original Wilson, smooth collar and Haar integral. At a field with kernel Q of rank q, split A=F_s P from im P to the full space as A_Q=QA and A_R=(1−Q)A. Then T=AA†. If A_Q is onto ker D, set L=I−A_Q†(A_QA_Q†)^−1A_Q on im P. Otherwise no exterior product supported on the marked rows can saturate all q zero modes, so the original local singular-source term is zero. Assume the onto case below.

## Exact residual determinant

L is the orthogonal projection onto ker A_Q. The Schur complement in the positive mass insertion is
  T^sharp=T_RR−T_RQ T_QQ^-1 T_QR=A_R L A_R†.
Charge-transpose and chiral covariance descend to Q, A_QA_Q†, and L. For example the local charge bilinear pairs im L orthogonally with im(I−L), since Lᵀ C=C L. Thus a skew source covariance may be restricted to im L by congruence; compressing K by L is the corresponding operator formula. Put K_L=L A_R† B_red A_R L, with B_red=D_red⁻¹−I on Q⊥. This is anti-Hermitian, chiral odd, and charge compatible. Its quartet frequencies (b_j≥0) therefore give
  p_{m,T}=p_red m^(q/2) √det(Q P Q | ker D) ∏_j(1+m² b_j²).
Here the determinant equality follows from the rectangular lemma applied to T^sharp and the continuous accretive δ>0 deformation, exactly as in the previous note. F_s(0)=1 gives T_QQ=Q P Q. No sector sign is inferred from an unoriented square root.

## Source wedge and bounds

For homogeneous physical regulator D_δ=δI+(1−δ)D and each fixed gauge field, consider the actual source coefficient times p_δ. The compressed covariance on im P has a pole (δ^-1−1)A_Q†A_Q for the rounded-soft part; the complementary hard part has none at Q because 1−F_s²=0 there. The positive power p_δ∼δ^(q/2)p_red means precisely q/2 pole pairs are needed in a nonvanishing term. Fewer pairs vanish in the limit, and more are impossible by rank q of the skew pole. If q>2d the raw 2d-row coefficient is therefore zero.

The top exterior power of the skew pole, with its factorial normalization in the Pfaffian expansion, is supported on the whole q-dimensional im(I−L) and has absolute size √det(Q P Q|ker D). Its wedge against any two-form kills every component of that two-form having a leg on im(I−L), so after selecting the pole all remaining soft and hard pairings restrict to im L. The remaining rounded-soft two-form has two skew singular pairs b_j,b_j per quartet of K_L; charge multiplication is unitary and does not change singular sizes. By unitary skew congruence, each term in an exterior norm bound for h residual soft pairs uses each b_j at most twice. After multiplying by m^h, the term is at most ∏_j(1+m²b_j²), since x and x² are at most 1+x² for x≥0. Finite source dimension absorbs the number of terms. The residual hard covariance (and any bounded original contacts) has operator norm ≤C/s on Q⊥, unaffected by the L compression. These statements also apply to uniformly bounded dressed coefficient rows whose actual field support lies in the fixed P.

With k residual hard contractions and d−q/2−k rounded-soft contractions, the pointwise singular-source term is thus bounded by
  C_{P,d} m^(−(d−k)) s^(-k) p_{m,T},   0≤k≤d−q/2 .
The exact singular part of the inserted gauge integral divided by Z₀ is at most ρ, because the insertion ratio on regular histories is at least one. Hence the same bound with ρ instead of p_{m,T} holds for the normalized singular contribution integrated in the original gauge law. There is no division by p₀ at a field where p₀ vanishes.

For six rows only q=4 survives and there is at most one hard residual pair, so the singular bound is C_{P,m}(1+s^-1)ρ. More generally for fixed d≥2, q≥4 gives k≤d−2. The rate ρ=o(s^(2d−2)) already sufficient for the regular mixed terms also controls every one of these singular terms. Growth of the physical source support or its norm, and the actual rate of ρ, remain separate analytic requirements. No revised score or full grading claim.

## Regular-sector refinement

Let Δ_reg=∏(1+x_j²)−1, x_j=m b_j, on a regular history. If a term uses at least two soft skew pairs and each selected x_j≤1, its product is at most max x_j²≤Δ_reg. If at least one selected x_j>1, discard factors ≤1 and raise each distinct remaining x_j to its square (multiplicity was at most two); their product is one term of Δ_reg. Thus regular terms with h≥2 soft pairs cost O(s^(-(d−h))ρ) rather than O(s^(-(d−h))√ρ) at fixed m. The stronger rate ρ=o(s^(2d−2)) is dictated only by the regular terms with one soft pair; absent those terms, ρ=o(s^(d−2)) would suffice for all the regular and singular contributions just described.
