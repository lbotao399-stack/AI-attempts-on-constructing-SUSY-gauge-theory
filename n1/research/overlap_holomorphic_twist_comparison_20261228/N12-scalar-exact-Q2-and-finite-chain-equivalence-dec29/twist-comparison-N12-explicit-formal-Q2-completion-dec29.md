# Explicit all-order formal N12 scalar survivor, including literal primary Q2 (Dec29)

The prior complete N12 scalar exact first-obstruction matrix identified the sole survivor with leading
  P0=Π[B(p2²S)(p1²S)+2(p2²B)S(p1²S)],
where B=b·b, S=c_1·c_2, Π opposite-spin scalar projection. The original actual First/Product/Scale rank theorem gives an exact moving physical associated cycle tending that P0 under its stated analytic hypotheses. Here we calculate the literal *formal* coincident primary Q1 and Q2 on this representative, and obtain a finite closed word P0+t P1+t² P2, complementing the earlier page-survival proof. This is an explicit formal two-loop benchmark for the physical moving class, not a physical raw Q2 match.

## 1. Primary n=2 fan and sign conventions

Pinned LLC main.tex commit f927e3492c1c8b730026041478fcc8ab62741a4a, blob03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, theorem b-00088 eq-sum-N4, eq-sum-N4-points, eq-sum-deltaC-norm. Restrict to pure BF gauge components C=ig c+Θ b/(ig), Θ=θ1θ2θ3 odd. D=−ig∂b+Θ/(ig)∂c on pure inputs. In the raw primary f=ε convention, Q0 c=−g ε_cc/2 and Q0 b=−g ε_cb, including the minus from Q0 crossing Θ in the latter. To use the checker Cartesian δ/g convention δc=+ε_cc/2, δb=+ε_cb, choose primary f=−ε, so Q0/g=δ. Q1 structure factor f² is unchanged, Q2 f³ flips sign. Define t=g/(32π²), after factoring common g, formal differential δ+t Q1bar+t² Q2bar+....

For P0(h=2,r=4) the only possible n2 fan removes two b slots and one c slot, produces two c outputs. Raw f=ε ordered D1D2D3 factor (−ig)^2 Θ/(ig)=+igΘ, output degree0 −g² c_D c_E. The raw primary graph prefactor (−1)^2 i^3/[2(32π²)^2]=−i/[2(32π²)^2] therefore gives −g³/[2(32π²)^2] times ε_ADR ε_BRT ε_CTE. With f=−ε and common g removed this becomes +1/2 ε-chain in Q2bar. Sum over all six ordered distinct input slots (if two b labels equal, the slots remain distinct), with the left odd deletion sign (−1)^position among residual c letters. The endpoint dotted contraction is squared, with coefficients +1,−2,+1.

The n2 endpoint displacements from eq-sum-N4-points are
 x_D=[1−r1+r1(1−r3)(1−r2)] z1+r1(1−r3)r2 z2+r1r3 z3,
 x_E=r4(1−r2) z1+r4r2 z2+(1−r4) z3,
 on r1,r2∈[0,1], r3,r4≥0,r3+r4≤1, weight r1 r2 r4.
Taylor splitting all three input derivative multi-indices among endpoints is exact by binomial expansion. Cache only the rational polynomial moments. A monomial r1^a r2^b r3^c r4^d integrates to c!d!/[(a+1)(b+1)(c+d+2)!]. Base weighted moment is 1/24. No fit to nilpotence or numerical coefficients is used.

The earlier raw f=ε expression incorrectly inserted into the normalized δ+ tQ1 convention was tested diagnostically and failed the second QME identity (3854 nonzero residual monomials). The algebraic normalization sign above was independently derived from primary Q0 and reviewed by U10; the corrected normalized expression then passes the exact identity. This record deliberately preserves both convention and diagnostic; no sign selection by a fitted nonzero result.

## 2. Explicit exact completion

Use exact Cartesian invariant basis from same prior source as the independent N12 raw Q1 checker; no floating point. Ordinary δ preserves h, Q1bar lowers h by1, Q2bar lowers h by2. Literal P0 is δ-closed, opposite-spin scalar, 693 monomials. Compute exact Q1bar P0, solve against full δ image of (N12,h1,r4) invariant basis (133 columns, exact selected invertible minor + complete rational residual reconstruction). P1 has 7929 monomials, 68 nonzero deterministic invariant basis coordinates, satisfying δ P1=−Q1bar P0 exactly.

Compute literal normalized Q2bar P0 by the primary n2 fan above. It has 2694 monomials; Q1bar²P0 has 3854. Check exactly
  δ Q2bar P0 + Q1bar² P0=0.
Then R2=Q2bar P0+Q1bar P1 is δ-closed. Solve against full δ image of (N12,h0,r4) invariant basis (32 columns), reconstruct P2 with 2526 monomials and 25 nonzero invariant coordinates; exactly δP2=−R2. This is not inferred from mere E2 dimension or modular rank. The complete formal expression
  P(t)=P0+t P1+t² P2
obeys (δ+tQ1bar+t²Q2bar+...)P(t)=0 exactly: P0 h2 forbids Q_n n≥3, P1 h1 forbids Q_n n≥2, P2 h0 forbids every positive loop. All ordinary δ closures, mixed sign and rational residual identities are checked on full finite monomial universes. P0 nonboundary at every formal page was proved independently by the full scalar D1 matrix and exact adjacent E2 zeros.

Both the first exact-basis run and the standalone rebuild EXIT0 with the complete primary Q2 identity and explicit finite correction sizes. The standalone source rebuilds the two invariant bases from scratch with no trusted pickle and prints complete exact sparse basis coordinates of both corrections for reproducibility; run receipt separately freezes them. No physical κ, ξ, or raw Q2 coefficient follows directly.

## 3. Precise remaining physical comparison

The actual separated-product word P_l and its finite corrected exact actual representative were constructed using the full first-action matrix and rank saturation. A raw coincident Q2 comparison would require the same-history independent physical second-order source and marked product corrections, plus the actual normalized scheme chain map through F1,F2; an arbitrary moving section may have t-order and t²-order changes. In a pinned comparable formal section the residual after P0 and P1 must match the exact primary R2 above modulo the specified δ/contact/EOM image with the same normalization and operator mixing. A mere zero cohomological obstruction or existence of the actual moving cycle is not yet this raw equality. No score and no assertion of unconditional physical full semi-chiral ring equivalence.
