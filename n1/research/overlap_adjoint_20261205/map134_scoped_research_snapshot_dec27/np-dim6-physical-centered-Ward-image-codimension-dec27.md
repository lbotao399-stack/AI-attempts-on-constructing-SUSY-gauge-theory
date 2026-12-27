# Actual centered dimension6 Ward-image codimension bound from the original high-field symmetry theorem

Signed /root/np_coefficient_rg, Dec27. This is a finite representation/rank consequence for the SELECTED common e=0 centered separated-field quotient, not an uncentered condensate theorem. It uses the complete ordinary parent classification in np-dim6-classical-neutral-scalar-Ward-image-parent-completeness-dec27.md.

## 1. Exact original supplier and notation

Symmetry blob 3d37f7dc1b91786a7556e9a66f32785911267f97 Theorem 3(c) and final paragraph of §8 identify, for each parity, the Spin(4) representation of each top-weight quotient \(\mathcal Q_w/\mathcal Q_{w-1}\) with the natural free polynomials of weight w modulo free field equations, with total derivatives STILL counted. The proof uses the convergence of \(I_q^{-1}\mathcal N\) to \(\mathcal N^0\) from Field equations and the limiting generators. Symmetry §8(b) explicitly uses \(I_q^{-1} e_\mu I_q=a_q^{-1} e_\mu\), with map between the two weights. Theorem 2(c) gives \(Q\) raising filtration by ≤1/2, commuting with translation (also from flux translation invariance, or algebra/graded Jacobi). Hence derivative images may be quotiented consistently in the top-weight spaces. This exact old result is conditional on its cited common analytic inputs and selected e=0 family, not a new assumption about high raw source derivatives or uncentered Ward constants.

Write \(S_6\) for the scalar multiplicity space of \(\mathcal Q_6/\mathcal Q_5\), \(V_5\) for the vector multiplicity of \(\mathcal Q_5/\mathcal Q_4\), and \(P^\pm_{11/2}\) for the left/right spin-1/2 multiplicity spaces of \(\mathcal Q_{11/2}/\mathcal Q_{9/2}\). All are complex. Define \(D_6\subset S_6\) to be ordinary translated divergences of \(V_5\). Up to lower weights, every scalar total derivative is of this form (factor the last derivative and project the preceding tensor onto vector components). Define \(W_6\subset S_6/D_6\) to be the span of the images of a single left or right supercharge contracted with the respective parent spinor. Other spins cannot combine with the charge to a scalar. Lower parent weights produce lower outputs and disappear here.

## 2. Exact dimensions by free jet count

For this narrow SU(2) computation the on-shell free derivative jets are:
\[
 F_L^{(n)}=((n+2)/2,n/2),\quad F_R^{(n)}=(n/2,(n+2)/2),
\quad \lambda_L^{(n)}=((n+1)/2,n/2),\quad \lambda_R^{(n)}=(n/2,(n+1)/2).
\]
Indeed commuting derivative spinor indices may be symmetrized separately; any epsilon contraction is either the free Weyl/Maxwell equation or its wave-equation consequence. Conversely the fully symmetric tensors are independent free plane-wave form factors \(\ell^{\otimes(n+2)}\bar\ell^{\otimes n}\) or the spin analogue, and by polarization span that representation. Gauge invariants with two adjoint letters use δ, with three use f; color parity and bosonic/fermionic swap determine allowed symmetry. Weight and spin parity automatically enforce neutral modulo4 for all scalar/vector cases below, without requiring a new intertwiner theorem for a continuous axial U(1).

At weight6, free scalars:
* Three curvatures, all same chirality: one each, Lorentz antisym spin1³ contracted with f. Mixed impossible. Count2.
* Four spin letters: two left and two right each spin-singlet pair has symmetric color \(1⊕5\), giving two scalar pair contractions. Four same-chirality spin letters have one invariant: \(\wedge^4(\mathbb C^3\otimes\mathbb C^2)\simeq\wedge^2(\mathbb C^3\otimes\mathbb C^2)^*\) by the invariant determinant, whose scalar singlet color/symmetry occurs once. Chirality mixed 3+1 cannot give both SU(2) singlets. Count4.
* Two curvatures and two derivatives: only one derivative on each, same chirality, jets equal (3/2,1/2) or mirror. The invariant bilinear of two identical such representations is symmetric (the product of two antisymmetric spinor forms), compatible with δ and bosons. Two derivatives on one curvature has no scalar pairing with the other. Count2.
* One curvature, two spin letters, one derivative: one left and one right spin. For F_L only derivative on left spin has \((1,1/2)\otimes (0,1/2)\otimes (1,0)\) containing a scalar once, with f color. Derivative on F_L has uncancelable spin3/2; derivative on right spin has uncancelable spin1 on right. Mirror once. Count2.
* Two spin letters plus three derivatives: no scalar, since equal on-shell jets needed, and odd total derivative count cannot give equal jets of same chirality; opposite chirality never have identical jets. One adjoint letter not a singlet.
Thus \(\dim S_6=10\).

At weight5, vectors:
* Two curvatures + derivative: one same-chirality each, with jets (1,0)×(3/2,1/2) or mirror; mixed curvature cannot give (1/2,1/2). Count2.
* Two opposite spin letters + two derivatives: only one derivative on each, (1,1/2)×(1/2,1) gives vector once. Same-chirality pair has incorrect left/right half-integer parity. Count1.
* One curvature + two opposite spin letters: one per curvature chirality, (1,0)×(1/2,0)×(0,1/2) or mirror. Count2.
No additional fields of weight5. Hence \(\dim V_5=5\).

At weight11/2, left-spinor parents:
* Two curvatures and one spin: the one fF_L²λ found in the ordinary classification. Other chirality curvature pair cannot have singlet with f. Count1.
* Three spins + derivative: one derivative on a left spin with two left and one right, jets (1,1/2)×(1/2,0)×(0,1/2) giving left spinor once. Derivative on the right spin has right1 and vanishes for this target. Three right spins before derivative completely symmetric (spin3/2); to assess a DERIVATIVE on a chosen nonidentical slot, the other two right spins are symmetric spin1 and derivative-right jet (1/2,1) has right1, so their right spins CAN contract to singlet. This possible wrong-integer left-spinor parent must be retained in the raw count, even though it is a total derivative or Weyl-null by the antisymmetric color and the product identity. See below for the revised direct proof. Count at most2.
* One curvature + one spin + two derivatives: only one derivative on each left curvature and left spin, \((3/2,1/2)\times(1,1/2)\) admits left spinor once, others fail the left or right target. Count1.
Consequently \(\dim P^+_{11/2}\le4\), mirror same. We now distinguish the last subtle wrong-integer candidate rather than undercount the derivative jet.

## 3. Binding wrong-integer derivative correction and safe codimension

For the three right-spin derivative parent with charge−3, the derivative slot is distinguishable: \(\bar\lambda^{(1)}=(1/2,1)\) and the other two right spinors in f have symmetric spin1. Their product contains a right singlet, so there is exactly one candidate. Its contraction may be written
\[
 R_\alpha=f^{abc}(D_{\alpha}^{\dot\gamma}\bar\lambda^{a\dot\delta})
                     \bar\lambda^b_{\dot\gamma}\bar\lambda^c_{\dot\delta}.
\]
The total derivative of the symmetric three-right tensor cannot produce a left-spinor right singlet (spin3/2 times derivative right spin1/2 gives 1 or2), so the naive total-derivative argument from the earlier integrated parent note was too quick. In fact R is not evidently zero: the two other spins give spin1, derivative jet is also spin1, and the color f permits this contraction. Direct free jet algebra shows nonzero monomials (different color and derivative slots). Thus retain this one classical parent; it has wrong integer charge−3, and q_L lowers integer by one in the ordinary free classical rule, so its image has charge−4, NOT the correct integer-neutral scalar X6/Y6. Since q_L \(\bar\lambda=0\) and \(q_L D\) inserts gaugino, it may have a classical charge−4 four-spin image with coefficient g. This correction does NOT provide an ordinary charge-zero four-spin descendant. The previous ordinary classification's correct-integer +1 conclusion remains valid, while its blanket exclusion of the wrong-integer parent must be replaced by this paragraph.

For the physical centered top-weight rank, two independent free TOTAL DERIVATIVE parent directions are present for each chirality: the correct-integer cubic P1 (divergence of the corresponding cubic tensor, with other placements Weyl-null), and \(\partial^2(F_{\alpha\beta}\lambda^\beta)\), proportional at free level to \(2\partial_\mu F_{\alpha\beta}\partial^\mu\lambda^\beta\) and nonzero by the free jets. They have distinct field number. The exact scaled profile map \(I_q^{-1}e I_q=a_q^{-1}e\) and convergence of centered null spaces imply rank of the corresponding derivative map(s) in the physical quotient is at least the free rank: choose these two independent images, and their determinant in some two testing coordinates is nonzero in the free limit, hence nonzero at every sufficiently deep q. Full Spin(4) intertwining allows projecting to the actual parent spinor multiplicity; the representations and all finite matrices converge in Symmetry §8. The argument applies on top-weight quotient (lower spaces are nested and converge to their free counterparts). No claim of equality of derivative ranks is needed; anomalous equations can increase the rank.

There remain at most \(4-2=2\) independent nonderivative top parent spinor copies per chirality. Q commutes with total derivatives, so such derivatives contribute only to D_6. Thus \(\dim W_6\le4\). Since \(\dim D_6\le\dim V_5=5\),
\[
 \boxed{\ \dim\big(S_6/(D_6+\text{left/right Q images})\big)\ge 10-5-4=1.\ }
\]
This is a genuine structural non-completeness of scalar Ward determination (centered physical separated quotient) under the original pinned symmetry construction. It is not a claim that the surviving direction is a particular X6/Y6 scalar, because quantum corrections may rotate the basis, including the residual-Z4-allowed wrong-integer scalar directions. If additional all-depth wrong-charge high-column control were proved at this weight, one could sharpen the rank statement within an actual correct-integer physical block; current pure-charge control in QO w9/2 does not supply that. Even a Q-exact centered direction leaves its own fixed old uncentered vacuum number undecided without the absolute scalar ledger. The bound therefore does not prove any nonzero VEV or nonperturbative effect. It shows why a generic assertion that the exact supersymmetry algebra forces EVERY high neutral scalar condensate absent cannot be deduced from the existing symmetry theorem.

## 4. Stronger actual codimension: an identically conserved derivative of the old axial vector

The vector multiplicity bound for D_6 can be improved by one without any anomalous-divergence assumption. In the actual centered old weight3 vector line of R (unique free vector bilinear, carried over by Symmetry), form the physical weight5 vector
\[
 {\cal C}_\mu=(e_\rho e_\rho\,\delta_{\mu\nu}-e_\mu e_\nu)R_\nu.
\]
All e commute, so its divergence is identically zero on the exact physical quotient. It is NONZERO in the top weight5 quotient: normalize the unique moving vector copy at q and use the exact scaled derivative matrix \(I_q^{-1}e I_q=a_q^{-1}e\) twice. In its free limit R is the nonzero conserved opposite-chiral bilinear and \({\cal C}_\mu\) becomes \(\partial^2R_\mu\). This is nonzero in the free local on-shell algebra (the two separately massless spinor momenta can have nonzero dot product; \(2\partial_\rho\lambda\,\partial_\rho\bar\lambda\) gives its nonzero form factor). Lower weight components cannot cancel this top free class. Equivalently choose the nonzero free detector coordinate and pass to q sufficiently deep by the same null-space and rotation convergence. The physical vector line at weight3 is unique, so normalizing it at q only scales the fixed R line; its fixed top C class is nonzero. We do not set \(\partial R=0\) in the actual anomalous theory; transversality of C is exact even when \(\partial R\ne0\).

Thus \(\dim D_6\le \dim V_5-1=4\). The preceding rank bound improves to
\[
 \boxed{\dim(S_6/(D_6+\text{left/right Q images}))\ge10-4-4=2.}
\]
No gap or spectral assumption beyond the original high-field theorem is needed. This is an actual centered Ward-image codimension bound, not a statement that two particular fixed scalar vacuum values are nonzero; the two unaccounted directions might still involve the wrong-integer sector, and their uncentered scalar coordinates require the separate absolute matching.

## 5. Exact derivative-quotient dimension and stable actual moving basis

The free divergence map \(V_5\to S_6\) has rank FOUR, not merely an upper bound. Two vectors are gradients of \(F_L^aF_L^a\) and \(F_R^aF_R^a\); their divergences are nonzero independent two-curvature derivative scalar classes by the massless form factors. The remaining two useful vectors are \(V^L_{\alpha\dot\alpha}=f^{abc}F^a_{\alpha\beta}\lambda^{b\beta}\bar\lambda^c_{\dot\alpha}\) and its mirror. Their free divergences have only one surviving derivative placement: the derivative on the curvature is Maxwell-null, the derivative on the opposite spin Weyl-null, and the derivative on the matching spin gives the unique \(F_L(D\lambda)\bar\lambda\) scalar (respectively mirror). The last two are nonzero by independent free jet coordinates, distinguished by curvature chirality, and have different field content from the first two. The fourth/fifth vector count from §2 is precisely completed by the derivative of R whose divergence zero was already used in §4. Thus the free rank=4.

By Symmetry §8 scaled derivative equality and convergence modulo null spaces, the same rank lower-semicontinuity argument as §3 gives actual \(\dim D_6\ge4\). The identically conserved C of §4 gives the reverse bound. Therefore the actual centered top scalar quotient by derivatives has **exact dimension six** (10−4). Moreover, its moving normalized finite coordinate derivative subspaces converge to the free derivative subspace: choose four independent actual divergence images whose normalized free limits are the four independent vectors just exhibited; because ranks equal four, these span the whole derivative image for all sufficiently deep q (after the finite-dimensional identification of quotient coordinates by \(I_q\)). Thus the corresponding six-dimensional complement has a stable moving basis approaching the two pure curvature cubes, the two neutral four-spin scalar contractions, and the two same-chirality charged quartics of the free top space. This supplies a genuine centered high scalar field-basis statement in the original construction, stronger than merely listing possible ordinary monomials.

It is NOT a formula identifying the original FIXED high primitive scalar VEVs, nor a continuous-integer charge symmetry. The actual Q-image subspace inside this six-dimensional derivative quotient can have rank up to four; its rank is at least two by the free Q on the curvature-cube parents and the same lower-semicontinuity (after removing the known common \(a_q^{1/2}\) phase). Extra directions can appear at positive weak order and need actual high source read. Consequently the physical dimension after also quotienting by Q-image lies between two and four. The exact high Ward algebra alone cannot eliminate all six scalars or determine a nonzero condensate. In a branch where the two extra charged-parent images are independently shown to have only charge±4 and the correct-integer physical subblock has been proved, this dimension count would imply two surviving neutral primitive scalar directions, but those additional charge-normalization hypotheses at weight6 are not currently supplied.

## 6. Independent exact jet multiplicity replay and charged parent's leading classical arm

Standalone exact BigInt character product check check_np_dim6_free_Ward_jet_multiplicities_dec27.js enumerates every weight mode of each free derivative jet, including the three adjoint color weights; multiplies symmetric factors (bosons) and exterior factors (fermions) in doubled-weight grades ≤12. Extracts each SU2 highest-weight coefficient by the alternating three root shifts (color and two Spin4 factors). Exact output:
\[
\begin{array}{c|l}
S_6& q=-4:1,\quad q=0:8,\quad q=+4:1\\
V_5& q=0:5\\
P^+_{11/2}&q=-3:1,\quad q=+1:3\\
P^-_{11/2}&q=-1:3,\quad q=+3:1.
\end{array}
\]
This does not impose any continuous axial symmetry on the actual physical quotient; the count labels the free representatives and sums as in §2–3.

The distinguishable wrong-sector parent's ordinary classical arm is in fact nonzero. Declare the conventional two-spinor sign by writing
\([q_\kappa,D_{\alpha\dot\gamma}]\bar\lambda^a_{\dot\delta}=c g\epsilon_{\kappa\alpha}f^{ade}\bar\lambda^d_{\dot\gamma}\bar\lambda^e_{\dot\delta}\), with nonzero c in the smooth supersymmetry convention, and \(q_L\bar\lambda=0\). Insert this into R in §3, raising both dotted indices with the same epsilon. The resulting scalar color-spin polynomial apart from the common \(c g\,\epsilon^{\alpha\kappa}\epsilon_{\kappa\alpha}\) factor is
\[
 f^{abc}f^{ade}\bar\lambda^{d\dot\gamma}\bar\lambda^{e\dot\delta}
                    \bar\lambda^b_{\dot\gamma}\bar\lambda^c_{\dot\delta}
 =-\frac32\,\bar\phi^2 ,
 \quad \bar\phi=\sum_b\epsilon^{ij}\bar\lambda_i^b\bar\lambda_j^b.
\]
Exact Grassmann computation in increasing slots (two spins per each of three colors) gives coefficient −12 on each of the three four-slot monomials involving two full colors; \(\bar\phi^2\) gives +8 on each. Both sides change conventions together if the epsilon raising differs by sign (two raisings). This is a genuine charged scalar at O(g) in the ordinary smooth Ward action, not a charge-zero X6 contribution. Its mirror yields the other charged quartet. It suggests that the top Q-image rank may actually be four in the original physical high quotient if a complete first-order high source contact/error comparison for this parent is obtained. Existing high Theorem3 only convergence of the zeroth-order action and does not suffice to detect an O(g) relation. Neither this candidate nor the ordinary neutral F-cube image decides the FIXED old uncentered VEV of a neutral four-spin. No native weak1 or all-power fixed-charge extrapolation is claimed.

## 7. Prior Xu actual weak1 supplier is precisely the missing charged-parent rank (pending confirmation of final scope)

The actual moving high parent in the separately signed np-Xu-A2-native-first-order-top-block-dec27.md, §1, is \(Y=f^{ABC}(D^{(\alpha}{}_{+}\lambda^{\beta)})^A\lambda_\alpha^B\lambda_\beta^C\), weight11/2 integer+3. This is exactly the reflection mirror of R in §3, not another irrep. Its detector \(\bar S^2\) is the charge−4 scalar. The earlier source proof's explicit binding §5 uses the complete high weighted profile list D≥8, product-cover and cutoff-first actual moving model, not an assumed classical operator relation. Its stated outcome is actual phase-normalized scalar \(\bar qY/g_q\) converging to a nonzero pure +4 scalar, with all wrong integer-block detector values suppressed beyond every power by actual bounded finite label window. The mirror follows from exact physical reflection. This is the actual source supplier required at the end of §6, if the complete final signed theorem was accepted (the independent review is being confirmed).

Given that supplier, the two charged Q outputs, after dividing by g and removing the common nonzero phase/engineering, have linearly independent limits in the two charged quartic directions, while the two actual neutral Q images from normalized F²λ parents have the two distinct nonzero free curvature-cube limits. The same stable six-dimensional derivative-quotient coordinates of §5 apply; the charged scalar lines have no lower weights or derivative contaminations, and exact Spin(4) scalar projection commutes with the charge contraction as in the prior actual source note. Thus a 4×4 minor on these four columns has a nonzero limit; actual rank≥4. The preceding abstract upper bound gives rank EXACT4, and the actual centered scalar quotient modulo lower weights, translations and both supercharge images has dimension EXACT2. Its normalized moving complement can be chosen converging to the two neutral four-spin primitive scalar directions. This is a statement about moving basis and rank, not exact continuous integer purity of arbitrary fixed old high fields or a particular nonzero VEV. Full uncentered scalar ledger remains independent even in this rank-exact case.
