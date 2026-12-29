# Canonical oriented formal marked Massey benchmark on S,S,Y6: leading (15/4) t X10 (Dec29)

**Formal result.** In the same pure SU2 BF relative complex and primary LLC quantum product with the specified two-mark common-root homotopy, set normalized t=g/(32π²), D^f=δ+t Q1bar+t²Q2bar+... using the primary f=−ε convention Q0/g=δ. Let S=c_1·c_2 and Y6(t) be the exact corrected BS class (B=b·b), with explicit choice below. Choose exact Z,U(t) with D^f Z=S⋆S and D^f U=S⋆Y6. Define the oriented Massey cocycle
  W(t)=S⋆U(t)−Z⋆Y6(t)−H_assoc(S,S,Y6(t)),
where the associator primitive convention is D^f H_assoc = S⋆(S⋆Y6)−(S⋆S)⋆Y6. Then W0=0 and
  W1 ≡ (15/4) X0 mod im δ,
X0=(1/2)Π[(p1J1) S (p2²S)] precisely the earlier N10 odd source with fixed Cartan-axis normalization. W(t) is closed by the primary product derivation and marked homotopy; dividing by t gives a finite polynomial cocycle with this nonzero leading class. Exact checker PASS reconstructs W1−(15/4)X0 as full δ image, not merely a Cartan signal. The actual physical m3 and κ prefactor are **not** established. This is a new formal low higher-product benchmark.

## 1. Choice of primitive and coefficients

Pinned LLC primary main.tex f927e3492c1c8b730026041478fcc8ab62741a4a, blob03cf6561b8a6c42e03b77ed6a5c686c1da0d7363. Use eq-sum-N4, eq-sum-product1, eq-product2A, eq-ring-common-root-homotopy, eq-1-25, eq-D-lambda, eq-W-jet-edge, eq-A-20 with normalized conventions previously checked in the N12 explicit Q2 packet.

Pick Z pure c in N4,h0,r3 with δZ=S² (12 monomials), so D^f Z=S⋆S exactly (no marked positive correction or higher differential on pure c). For Y0=BS use earlier exact δ primitive P of SC, C=p2J1−p1J2, and raw product correction M satisfying Q1bar mixed(BS)=δM (earlier m1(S,B) before f sign convention). Choose Y1=2P−M, so δY1+Q1barY0=0, then Y2 from δY2=−Q1barY1−Q2barY0 by exact linear solve. Sizes Y1=45,Y2=6, exact finite Y(t)=Y0+tY1+t²Y2 full closedness, no higher possible h.

Choose U0=BZ, hence δU0=S Y0. Expand
 U=U0+t U1+t² U2,
 δU1=S Y1+m1bar(S,Y0)−Q1bar U0,
 δU2=S Y2+m1bar(S,Y1)+m2bar(S,Y0)−Q1bar U1−Q2bar U0.
First equation solved exactly using N8,h1,r3 δ span (initial U1 297 monomials). In the second equation one MUST allow a δ-closed change of U1: residual has potential h0,r4 first-obstruction component and ordinary δ alone need not suffice. Use the exact δ cycle basis from N8,h1,r3, together with N8,h0,r3 δ source columns, to solve full second-order equation. δ-closed adjustment has 183 monomials and U2 has 105. Exact full residual zero; no higher terms (total h2). The second-order adjustment is substantial: the provisional first-order W1 coefficient before it differs, so do not drop that step.

## 2. Product m1 and m2 primary signs

For one-loop m1bar(A,D) with A pure c and D containing b, eq-sum-product1 removes one odd c from A (left deletion sign), one even b from D, and outputs c. Primary C/D from pure components C=ig c+Θ b/(ig) and D=−ig∂b+Θ/(ig)∂c give raw f=ε coefficient −eps as in earlier m1Sb; changing primary f=−ε flips this to +eps in m1bar. The derivatives on A's residual letters distribute by ordinary Leibniz. Input c derivative splits into output-C with coefficient r1 and residual-A with −r2; b derivative splits into output-C with (1−r1) and residual-A with +r2. Use exact simplex moments and dotted contraction p_C1 p_A2−p_C2 p_A1.

For m2bar(S,Y0) eq-product2A, only fan and Γ_B survive. Γ_A contracts both S letters and leaves ∂3² acting on no residual A fields, hence zero.
Fan: two ordered D_c factors give −Θ1Θ2/(ig)^2 ∂c1∂c2=+Θ1Θ2/g²; D_b²=−g². The two output constant superfields give −g² c_X c_U (even), total +g² Θ1Θ2; grouped left Berezin integration d³θ1 d³θ2 on Θ1Θ2 contributes − (odd group2 crosses Θ1). With primary +1/(2C²) prefactor, normalized coefficient −1/2 f². The factor ∂_A=0 gives dotted contraction product −r1r3 (p_X∧p_U)^2. Weight (1−r2−r4), simplex r2,r4, units r1,r3. Input c derivatives z13,z23 split with coefficients (r1(1−r2),−r2r3) and (−r4r1,r3(1−r4)) on the two outputs as directly read from the primary exponent. Both b inputs undifferentiated.
Γ_B: one D_c, two D_b gives +igΘ; primary constant C output is on its LEFT, ig c·igΘ=−g²cΘ=+g²Θc. Primary −1/C² prefactor gives normalized −1 f². Input c derivative z23 splits as (r1r3,−r4) on output C and residual A, dotted contraction squared between C and residual A; weight r1r2r4, simplex r3,r4.
All moments calculated as exact polynomials. Full literal two-loop product Leibniz identity on S,Y0 verified:
 δ m2 = S Q2barY0 + m1bar(S,Q1barY0) − Q2bar(SY0) − Q1bar m1bar(S,Y0).
Raw alternative fan/Γ_B sign diagnostics fail the identity: fan sign without the grouped Berezin crossing is incorrect. The correct sign is derived from left Berezin and primary output ordering, not fitted to a nonzero Massey signal.

## 3. Actual marked formal associator, not an arbitrary δ primitive

For even closed inputs let h(A,D;B) be the primary double-mark common-root homotopy with q h=A⋆(D⋆B)−D⋆(A⋆B). For root 1 it is the marked commutativity homotopy. Then the full oriented associator primitive is
 H_assoc = S⋆h(S,Y6;1) + h(S,Y6;S) + h(Y6,S⋆S;1).
Taking q gives successively S⋆(S⋆Y6−Y6⋆S), S⋆(Y6⋆S)−Y6⋆(S⋆S), Y6⋆(S⋆S)−(S⋆S)⋆Y6, exactly the chosen orientation. All three terms are required.

At leading order t only the n=0 double-mark triangle contributes. Marks 13,23 set z13,z23=0, forcing one physical contraction between vertices 1=A and 2=D (parallel marked edges otherwise vanish). Eq1-25 gives λ_A∧λ_D simplex ∫ exp[−(r1 λ_A−r2 λ_D) z12]. Scalar loop normalization −1/(8π²), λ→−p/2 gives wedge factor1/4. In edge order (12 physical,13 mark,23 mark) right-to-left auxiliary contraction ∂b2 crosses odd b1 once, yielding −. The one differentiated contracted c (S or S²) and undifferentiated b (Y0) produce one additional minus relative to the raw polynomial triangle kernel with input derivative factors (r1 p_A−r2 p_D)^a(−r1 p_A+r2 p_D)^d, by eq-W-jet-edge −2∂z/+2∂z and λ=−p/2. Net normalized t coefficient −1 times that explicit triangle derivative operator h_triangle(A,D), with standard left odd removal and residual dotted contraction. Root B is spectator. Consequently
  H1 = −[2 h_triangle(S,Y0) S + h_triangle(Y0,S²)].
This identity is evaluated from the specified primary homotopy, not from freely choosing a δ preimage that could shift a closed X component. The exact ordinary polynomial identity δH1=δWbase is independently verified, Wbase=S U1−Z Y1+m1bar(S,U0)−m1bar(Z,Y0) (any δ-closed U1 adjustment leaves this identity unchanged). An initial diagnostic omission of the S⋆h(S,Y;1) commutator was detected by 102 residual monomials; using all three primary homotopy terms gives exact equality. That correction is algebraic from common-root identity, not an arbitrary adjustment of H.

## 4. Exact nonzero result and comparison meaning

Define W=S⋆U−Z⋆Y−H_assoc. Product derivation and three-term homotopy give D^f W=0. W0=S BZ−Z BS=0 by ordinary graded commutativity. First positive coefficient computed using full adjusted U1 and H1 has 942 monomials, δ-closed. Its Cartan restriction is 15/4 times X0's signed axis monomial. Stronger exact check solves W1−(15/4)X0=δV over the full N10,h1,r4 invariant source basis, so this is an exact relative source comparison, not just a Cartan detection. Previously independently certified Hδ(N10,h1,r5)=1 and E2 survivor there persists all loops. Hence W(t)/t has nonzero formal cohomology class with stated leading coefficient.

In an A∞ convention q m3=right−left, a compatible minimal transfer using these primitive choices would carry the opposite oriented combination H+Z⋆Y−S⋆U (i.e. −W); the unambiguous polynomial coefficient calculated here is for W as explicitly defined. This is a formal marked higher homotopy benchmark. The actual physical low effective A∞ rigidity theorem, *if* an actual chain product transfer exists, forces its oriented coefficient by qX=κY and S²=ξ1 in the same physical unit conventions. Relating the formal coefficient just computed to actual high-order marked source normalization still requires proving that physical transfer / matching. One must not infer physical κ=const·ξ/t without same-history actual homotopy and normalization. No physical raw Q2, actual prefactor, or ξ proof.

All full rational diagnostics and standalone rebuild EXIT0; no random rank assumption. Independent narrow sign review checks algebra of triangle aux/derivative normalization and two-mark product signs, not independent primary full routing or numerical replay. Author checked primary source and exact polynomial residual identities.
