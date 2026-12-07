# B02: a localized positive mass insertion for the missing low-band source term

This is an exact alternative to the extensive connected mass pressure. The partition estimate stated below as a sufficient condition is still open. All gauge integrals use the original AP overlap, Wilson and smooth collar at the same β=4 log N with no resampling.

## Fixed-rank determinant and positive Pfaffian

For regular D put B=D⁻¹−I. The half-normalized GW identities imply B†=−B, {γ5,B}=0 and Bᵀ=CBC⁻¹. Let P restrict to all spin/color entries on a fixed finite site support. Let F be a real spectral function of D†D with 0≤F≤1 and F(0)=1, either the sharp low-band projector or the rounded choice below. Set T=FPF, S=(I−mT)^(1/2), and D_{m,T}=SDS+mT for fixed 0<m<1. Rank T≤rank P and T commutes with γ5 and obeys charge-transpose covariance. Accordingly CD_{m,T} is skew, and at T=I this is exactly D_m. The determinant lemma gives

  det(D_{m,T})/det D = det(I+m B T) = det_{im P}(I+m K),     K=P F B F P.

The first equality follows by factoring S and multiplying the resulting (I−mT) determinant into the matrix under det; the second is the rectangular determinant identity. K is anti-Hermitian and chiral odd. The charge antiunitary C⁻¹ followed by conjugation squares to −1 and anticommutes with K, so it preserves each imaginary eigenspace; chirality pairs opposite frequencies. The nonzero eigenvalues therefore come in quartets (+ib,+ib,−ib,−ib). In the oriented Pfaffian the exact ratio is M=∏_j(1+m² b_j²), with one factor per quartet and positive sign by continuity.

For singular D, hold T fixed and use D_δ=δI+(1−δ)D in this algebra before δ↓0. The operator S D_δ S+mT has strictly positive Hermitian part, hence its real Pfaffian retains the positive orientation from m=0. Its continuous singular limit is nonnegative, including when exact modes cannot saturate. Let Z_{m,T} denote the original gauge integral with this one positive insertion, and ρ=Z_{m,T}/Z₀−1≥0. Then E₀ M≤1+ρ and E₀‖K‖²≤ρ/m² in the original massless sea; the excess above E₀M is the nonnegative exact-zero contribution. For two raw rows this already isolates the needed local low band after adding the vanishing spectral contact.

## A quasi-local filter equivalent to the sharp window for the compressed inverse

For 0<s≤1/2 use F_s(u)=s²(1−u)/[u+s²(1−u)], u=D†D. It has the exact representation F_s=s/(1−s)·(Re D_s⁻¹−I). The uniform Wilson sign gap and massive weighted-resolvent estimate give ‖e^{a dist} F_s e^{−a dist}‖≤C for |a|≤c s. Thus F_s P is exponentially localized at range O(s⁻¹), including field differences outside a larger buffer by the same resolvent identity. This is not strict link locality.

Write K_sharp=P 1_{0<|D|≤s} B P on regular fields. In the scalar spectral tail comparison, the multiplier (1_{σ≤s}−F_s²)B has size ≤Cσ/s² for σ≤s and ≤Cs⁴/σ⁵ for σ>s; |B|≤1/σ by the overlap circle. With the original site-local expected spectral count C_P(t⁴+η), η=β⁻¹+N⁻⁴, compression Jensen and a dyadic sum give

  E₀‖K_sharp−P F_s B F_s P‖^q ≤ C_q [s^(4−q)+η s^(-q)],   q=1,2,3.

The high side sums because 5q>4, and the low side is bounded by s^(-q) times the count. At s=β^-b with 0<b<1/q, this error vanishes. Therefore proving ρ→0 for this particular rounded, quasi-local T at one fixed m would remove the missing two-row filter in the original massless problem for the stated bounded local coefficient family. The site contact of the raw inverse contributes O(s⁴+η) in mean. This is not yet an estimate of ρ. Finite rank alone does not control the sharp or rounded low-band matrix.

## Regular multiple minors and exact singular four-row saturation

In the charge-skew matrix made from K, each quartet gives two equal skew singular pairs b_j. By unitary skew congruence, any fixed pure-soft 2d row minor is bounded by C_P times the sum of products of d distinct skew-pair frequencies (each b_j can occur twice at most). Split such a product of (m b_j) into two groups with distinct indices within each group and the first nonempty. The squares of their products are respectively bounded by M−1 and M. Thus its original μ₀ average in absolute value is at most C_{P,m}√[ρ(1+ρ)]. This does not require a third inverse moment of a single spectral frequency. When mixed with hard propagators, the simple uniform estimate on each hard centered covariance for the rounded split is C/s, from |(1−F_s²)B|≤C/s. Any term with at least one low contraction and at most d total is therefore bounded in regular μ₀ average by C_{P,m} s^(−(d−1))√[ρ(1+ρ)], after expanding the exterior power. In particular ρ=o(s^(2d−2)) is a sufficient regular-sector rate for all these mixed terms. No such rate is established.

For exact zero modes let Q=1_{ker D}, q=rank Q, and split the determinant I+m(D_δ⁻¹−I)T over Q and its complement. For q>0 and T_QQ invertible, the leading zero block is (m/δ)T_QQ. Its Schur complement in the other block tends to I+m B_red T^sharp, where T^sharp=T_RR−T_RQ T_QQ⁻¹ T_QR is positive and charge/chirality compatible. Thus the inserted Pfaffian on the singular field equals

  p_red · m^(q/2) · √det(T_QQ) · √det(I+m B_red T^sharp)
  ≥ p_red · m^(q/2) · √det(Q P Q | ker D).

Here p_red is the positive reduced Pfaffian magnitude, and F_s(0)=1. If T_QQ is singular, positivity implies an exact kernel vector in Q annihilated by T; the inserted Pfaffian and local purely saturated zero-mode wedge both vanish. All square roots in the formula are nonnegative with the orientation fixed from the accretive deformation.

For four original marked rows, exact zero sectors can contribute only when q=4. In this case the pure saturation magnitude is bounded by C_P p_red√det(QPQ|ker D), by projecting the four local rows into ker D and using the exterior norm of P|ker D. It is therefore bounded in actual gauge integral units divided by Z₀ by C_P m^-2 ρ. If q>4 every four-row raw term vanishes. This controls *pure* four-row saturation from the same single positive insertion target; six or more rows may additionally require residual inverses from nonzero modes on the singular field. No general estimate for these mixed singular minors is claimed.

The ambient task is now an actual estimate on this finite-rank relative partition. Neither local curvature concentration, a spectral count, nor a thermodynamic limit with an m-independent pressure error supplies it.
