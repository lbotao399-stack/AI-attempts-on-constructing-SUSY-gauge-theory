# Technical review supplement to the common-schedule short-distance proof

Li Botao, operator; OpenAI Dot, independent cross-family review, 26 December 2026 UTC. Research-only, no score change. Original proof and checker by Claude Opus 5.6 (Anthropic) are unchanged. This supplement applies specifically to PR #951, head a64a30023596223667fb408907554593b3c6c544, original proof blob 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2, and uses its definitions and numbering. All its 22 listed local source pins were independently matched. We record the following technical precision repairs to the short-distance proof only; no field-equation result, weight-four comparison to the older trajectory, or stronger perturbative asymptotic is inferred.

## 1. Degree budget in Lemma 2

For each subset J of the fixed original label set, replace the merely uniform hypothesis deg P(J) ≤ m₀ by

    d(J) = Σ_{i∈J} floor(2w_i/3),   deg P_s(J) ≤ d(J).

Here d(J) ≤ m₀=floor(2k w̄/3). The raw single-label Wick stencils (6) satisfy the bound, since each factor has dimension at least 3/2. Every connected Wick term in (18) on a partition J=⊔J_i has at most Σ_i deg P_{s+1}(J_i) ≤ d(J) open slots; contraction removes two and a constant orientation term does not increase the degree. Hence the hypothesis propagates. The proof of (20) has at most d(J)+1 ≤ m₀+1 paths, including the farthest label, and (19) remains unchanged. This is not true for arbitrary input forms of degree m₀ for each part of a partition; the allocated invariant is necessary. All bounds of (21)–(22) apply to the actual family of generated forms with this allocation.

## 2. Odd signs in Theorem 2 and (23)

Let η_i have the parity of the i-th field and supercommute with the fields. Fix increasing label order in every monomial η_J, and write b(J) for the number of odd labels in J. If w_J denotes the scalar in physical increasing field order, set

    σ(J) = (−1)^{b(J)(b(J)−1)/2},    c_J = σ(J) w_J.

The source exponential is exp(Σ_i η_i O_i − Σ_{|J|≥2} c_J η_J). Equivalently use the source-order coefficients c_J in (18),(23) and convert to field-order w_J after every reading. For a partition π only even blocks contribute, since odd scalar blocks vanish. Then σ(J_total)=∏_{B∈π} σ(B): the cross products b(B)b(B') are even. Reordering the η blocks to increasing global order contributes precisely ε_π, the sign of the odd-label permutation. Thus

    σ(J_total)[η_{J_total}] exp(Σ_B c_B η_B)
       = Σ_π ε_π ∏_{B∈π} w_B.

This is (11) in field-order convention; the coefficient-to-physical-word conversion applies also to the remaining connected flat cumulants in (23) and (28). If the original w_J are instead defined directly as source coefficients, the global σ(J_total) must multiply their partition sum. Absolute estimates, reflection of filled words and their scalar cancellation are unchanged because the conversion uses unit real signs and the same convention at all levels (Products §2, source order). For example two odd labels have σ=-1; no additional interblock sign should be inserted within their block.

## 3. Retained coefficients and actual finite-box error in (28)

The second estimate in (17) reads the retained part on a common box only. Write U(P)=Σ_{m,ξ}|c(ξ)|∏_a(1+|ξ_a|) without exponential weight. At s=q−K the correct form of the bound for the full polynomial is

    U(P_s(J)) ≤ P_q^C (|A_s(J)|₁ + |R_s(J)|₁)
                  + P_q^C exp(−c'_j b_s) |P_s(J)|_{κ,1}.

Use Phase §3 (5), blob 74ff4c73469dbef9ecc1b11e5e54a8da1c763000. Its common-box recovery extends to any retained fixed degree here by polarized derivatives in independent non-tree link directions and formal ordered (unprojected) letter slots, each with a polynomial-in-box-length cost; the sum over the axial curl representation costs the moments in (17). No inverse of the occupied band projection is used. On the extended chart equality of retained axial coefficients follows by these derivatives; discarded long, winding or exceptional branches stay in the remainder, not in that regular germ. The exponential-weight tail pays all fixed-degree polynomial weights (decrease its positive exponent if needed); the separated-label distance in (16) is retained.

Inserting the already established bound |P_s|_{κ,1} ≤ P_q^{CK} L^{CK}, the new term is at most

    P_q^{CK+C} L^{CK} exp(−c'_j b_{q−K}) = o(ε_q³).

Indeed the reciprocal rate and constants are delayed in Integration (3)–(4); in this interior window x_s/x_q→1; b_s grows as a fixed positive power of log x_s while log P_q and K are powers of loglog x_q. In particular the c'_j b_s exponent dominates log(P_q^{CK+C}L^{CK}) and (1+loglog x_q)^4. The same argument, with the bounded number of factors from item 1, applies to products of terminal U(P_s). Lemma 1(c) then gives the original bound P_q^C(L^{-29K/10}+ε_q³) for terminal connected cumulants in (23), with an additional o(ε_q²) from the tails. Equation (28) follows with the same O(ε_q²).

## 4. Exact zero readings before using Columns in (25)

Define B_s to be the compact linearized representative of the ideal reading of F'_s in (24), with the same normalization M_{q,s}^{w−4} and level-s units (the factors t_s sqrt(β_q), h_s and profile units as in (3),(24)). By the proof just before (25), the actual finite reading defect is

    d_s = 𝒫(F'_s − B_s),
    sup_{q≤s≤t} M_{q,s}^{4−w} |d_s|
        ≤ P_q^{CK} L^{CK} (t_q+exp(−c'_j b_{min})) =: δ_q,

where b_min is the minimum b_s in the window. The power C may increase for all fixed profile/field orders; even if w<4 the normalization costs at most L^{CK}, already included. The bounds used in Lemma 4 and item 3 make δ_q ≤ exp(−c log x_q) for some c>0, after enlarging constants and increasing the delayed onset. Thus δ_q remains o(ε_q³) after any fixed polynomial P_q^C L^C.

Use a compact right inverse ℛ_s of the actual finite profile-reading map through w, bounded by P_q^C in the common units. Specifically the Fields (5) stencils and the finite profile triangular inverse of Columns §3 supply it: replace their stencils by the linearized forms of (24) in the flat calculation, and apply the actual map 𝒫𝒞. The resulting compact reading matrix differs from the stated invertible triangular one by the higher-curvature t_s terms (and, if applicable, the finite-box tail of item 3); hence invert it by the finite Neumann perturbation of the triangular inverse. This yields exact readings in the same covariantized form class; no formal approximate cancellation is used. Define

    B̂_s = B_s + ℛ_s d_s,   Q_s = F'_s − B̂_s.

Then 𝒫Q_s=0 exactly. The open step A_s^op includes the L⁴ children; consequently

    Q_s = A_s^op Q_{s+1} + (A_s^op B̂_{s+1} − B̂_s).

Columns (2),(3) for T^op give the first term's bound C_j L^{3−w}|Q_{s+1}|. The original compact mismatch A_s^op B_{s+1}−B_s costs C_j M_{q,s}^{w−4}. The two explicit reading corrections cost at most P_q^C L^C δ_q M_{q,s}^{w−4}: apply the ordinary finite-order bound to the compact right inverses, using the maximum of the finitely many lower-weight rescalings and the fixed profile factors. Thus after large delayed onset, with a larger pre-ratio C_j,

    |Q_s| ≤ C_j L^{3−w}|Q_{s+1}| + 2C_j M_{q,s}^{w−4},
    |Q_s|/M_{q,s}^{w−4} ≤ (C_j/L) |Q_{s+1}|/M_{q,s+1}^{w−4} + 2C_j.

The initial Q_t is zero up to the explicit compact correction and the already bounded initial form errors. Since C_j/L ≤ 1/2 after delay, |Q_s| ≤ C'_j M_{q,s}^{w−4} and |F'_q| ≤ P_q^C. This is the bound needed from (25), with no per-step polynomial amplification. The source proof's factor-counting triangular statement loses only the same o(ε_q³) reading correction. The inverse and contractions still cost fixed polynomial factors, so the original conclusion of Lemma 4 follows.

## 5. Absolute scaled kernel error in (30)

Replace the phrase “relative error C'_j ε” for each line by the absolute estimate obtained from Lemma 3(d). If K_t^{αβ} is a line between differentiated letters/curvatures of engineering dimensions Δ,Δ', and K_0^{αβ} is its continuum kernel evaluated at X=ε(u−v), then on the separated compact profile region |X|≥δ₁,

    |ε^{−Δ−Δ'} K_t^{αβ}(u−v) − K_0^{αβ}(X)|
      ≤ C'_j ε |X|^{−Δ−Δ'−1}.

The rescaled kernels are bounded uniformly there, even if a continuum tensor entry vanishes. For any fixed Wick graph, telescope the products of these rescaled matrices one line at a time; their error is bounded by C'_j ε times the fixed separated profile norm and number of lines. The vertex approximation after extracting ε^{w_i} has the absolute error O(ε+P_q^C t_q) by the stated Fields (5) stencil estimate. The smooth separated Riemann sums have the same absolute O(C'_j ε) bound, with no division by a vanishing component. The cumulant graph count is bounded by item 1. Therefore (30) holds as stated with O(P_q^C L^{-2K}+ε_q³).

These precisions preserve the original final error bound in Theorem 1 and the conditional scope of Theorems 2–5. They do not provide additional interacting estimates, resolve field-equation or derivative-label relations, or establish a coefficient at order of the running coupling. Original author and checker unchanged.

**Independent supplement verification.** A second review checked the five repairs against the original exact proof. In §4 the right inverse is taken in the actual covariantized reading class, so Pℛ_s=Id; if ℛ_s denotes the flat lift, use P𝒞ℛ_s=Id and add 𝒞ℛ_s d. By Integration (3) the reciprocals of the relevant rates are bounded by (1+log log x_s)^{1/10} after delay, while b_s is of order (log x_s)^2. Thus c'_j b_s dominates both log x_q and the (log log x_q)-power losses in P_q^{CK+C}L^{CK} throughout the window; the restored finite-box tail is below the stated error. This supplement is conditionally accepted as a precise repair of the short-distance proof, not an independent proof of the analytic packets. The original companion on field equations remains outside scope.
