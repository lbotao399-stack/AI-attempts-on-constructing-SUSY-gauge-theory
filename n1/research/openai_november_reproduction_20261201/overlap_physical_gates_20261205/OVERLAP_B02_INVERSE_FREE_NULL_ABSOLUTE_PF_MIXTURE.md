# Inverse-free null-aware absolute B02 form with the actual signed Pf mixture

This is a **conditional absolute source form bound** for finite original odd polynomials, extending the exact free-time null and directional contraction result in OVERLAP_B02_FREE_AP_GRADED_RECONSTRUCTION_NULL.md to full ordered Berezin coefficients. It treats same-half Wick terms and physical Pf zeros without dividing at a changed history. The original AP Majorana action, physical ordered/reflected source rows, and true conditional Pf normalization stay in place. It is not the unrestricted ambient B02 comparator convergence.

## Exact raw source replacement and all possible contacts

Let \(A=C D(U)\) be the actual skew Majorana matrix at the history U, in its usual ordered Grassmann algebra; the physical top integral has weight \(\exp(\psi^T A\psi/2)\). Let \(A_0=C D_0\) be the free AP reference on the same lattice, used only to pick a source preimage. For a chosen primitive positive source row \(v\), choose \(\eta=A_0^{-T}v\); \(v^T\psi\) denotes its linear Grassmann factor. The rest of a monomial in the actual \(\Theta P_1 P_2\) is \(Q(\psi)\), with all genuine gauge coefficients treated as fixed at the current gauge history. For Grassmann left derivative \(\partial_\eta\), integration by parts gives exactly, with the test row placed first,
\[
 \int (v^T\psi)Q\,e^{\psi^T A\psi/2}
 =
 \int(\delta v^T\psi)Q\,e^{\psi^T A\psi/2}
 -
 \int(\partial_\eta Q)\,e^{\psi^T A\psi/2},
 \qquad \delta v=(A_0^T-A^T)\eta .
\]
Indeed \(\partial_\eta\exp(\psi^TA\psi/2)=((A^T\eta)^T\psi)\exp(\psi^TA\psi/2)\) and the full derivative integrates to zero. Any graded signs from moving the distinguished row to the front are exactly the original ordering signs, not an assumed positive Wick expansion. The second term records every original possible Grassmann contact with coefficient \(\eta^T w_j\) for the other actual rows \(w_j\) in Q. If these vanish individually, the replacement is raw exact even where the current Pfaffian is zero. This derivation does not require \(A^{-1}\) or Wick division.

For the literal gauge-invariant free-null cubic example, the distinguished row is a spatial zero-mode packet of fixed color with temporal sum zero in a positive time interval I of length L. Its actual positive gauge transport stencil is frozen at identity (or a common exact gauge equivalent). The AP kernel in the previous note shows \(\eta\) is exactly supported on I, keeps that color, and \(\|\eta\|\le CL\|v\|\); temporal gamma and local C do not change color or time support. In each nonzero epsilon component of \(P=\epsilon_{abc}(\psi_t^a-\psi_s^a)\psi_u^b\psi_v^c\), other positive rows have distinct colors; every negative reflected row is time-disjoint from I (irrespective of its own field-dependent transport). Thus all contacts vanish identically. The same criterion works for any finite sum of **actual** odd ordered row monomials containing at least one such contact-null positive row. A linear source with frozen identical covariant color coefficient times a zero-sum temporal packet is another instance. It is not claimed for arbitrary clover/time products whose actual coefficients destroy temporal cancellation. If contacts are merely small, keep their explicit lower-degree terms; no normal-ordering prescription is silently substituted for the physical polynomial.

## Suppressed row from the true donor, including large distant perturbations

Suppose all changed Wilson links from the free AP reference are at temporal distance at least R from I, with their actual endpoint donor sign gaps uniformly fixed, and the original positive source paths defining v and the distinct-color rows frozen as above. Nonflat or hot distant link values are allowed. The exact sign contour resolvent difference \((D-D_0)P_I\) has operator norm at most \(C e^{-cR}\): the free endpoint Wilson resolvent must reach the actual finite-range donor changes before applying their uniformly bounded operator norm and actual changed resolvent. Exponential weighted locality gives volume-independent constants. Since \(A\) is skew, \(\delta v=(A-A_0)\eta\) with local unitary C factor, so
\[
 \|\delta v\|\le C L e^{-cR}\|v\|.
\]
This is a true raw defect insertion, not an inverse times a row at a near-singular changed history.

## Bound the original normalized conditional form, not its pointwise Wick ratio

For each actual candidate, allow an **actual** invertible good anchor \(A_{\rm g}\) (possibly depending on its cold subset as in the original sparse full-collar Haar proof), with physical positive \(p_{\rm g}=|\operatorname{Pf}A_{\rm g}|\), \(\|A_{\rm g}^{-1}\|\le C N\), and rooted trace budget \(\Lambda(U)=\|A_{\rm g}^{-1}(A-A_{\rm g})\|_1\). A fixed-degree raw ordered \(2k\)-row moment obeys
\[
 |{\cal F}_{w_1,\ldots,w_{2k}}(A)|
 \le C_k p_{\rm g} e^{\Lambda(U)/2}\prod_j(N^{1/2}\|w_j\|).
\]
To see this, normalize nonzero rows individually to norm \(N^{-1/2}\) and expand the Pf of the exact finite sum of skew source wedges \(w_{2j-1}w_{2j}^T-w_{2j}w_{2j-1}^T\), each with its own auxiliary variable. The coefficient of their product is the actual original raw Berezin moment (in its literal row pairing order). At unit variable radii the relative source trace norm costs \(O_k(1)\) by the anchor inverse bound; the determinant upper \(|\operatorname{Pf}(A_{\rm g}+\Delta)|/p_{\rm g}\le e^{\|A_{\rm g}^{-1}\Delta\|_1/2}\) holds even at Pf zeros. Cauchy extraction and exact multilinearity restore the displayed row-norm product. Zero rows by continuity. This is a raw **signed** source bound, not an assumed conditional inverse or independent positive Pf measure.

For a contact-null fixed-degree original polynomial whose physical primitive row norms are at most \(C_P N^{-1/2}\), the replaced row therefore gives
\[
 |n_P(U)|\le C_P L e^{-cR}\,p_{\rm g}(U)e^{\Lambda(U)/2}.
\]
If contacts do not vanish, add \(C_P p_{\rm g}e^{\Lambda/2}\sum_j|\eta^T w_j|\) from their exact lower-degree forms. The condition on the other source rows is a **physical norm/stencil** hypothesis and must be checked for nonclosed literal sources; no rescaling to make the Pf ratio fake-small is done.

Divide by the actual conditional vacuum \(Z_{\rm phys}>0\):
\[
 |\langle\Theta P_1P_2\rangle_{\rm phys}|
 \le C_P L e^{-cR}
 \frac{\int p_{\rm g}(U)e^{\Lambda(U)/2}\,dW_{\rm cond}(U)}{Z_{\rm phys}},
\]
for the contact-null mixed terms (with optional contact budget added). Here \(dW_{\rm cond}\) is the original compact Wilson/collar measure on the released links. No term has been divided by its changing pointwise Pf, and there is no positive surrogate for the actual paired source weight. If the actual conditional family is reflection-invariant, the reverse mixed term follows by conjugate reflection; otherwise apply the same null argument to the reflected source with its own prescribed stencil/separation.

## True sparse full-collar example and comparison scope

In the genuine growing spaced Haar pivot law of OVERLAP_GROWING_SPARSE_TRUE_HAAR_SIGNED_MIXED_CONDITIONAL.md (published #268), choose pivots away in time from the null interval and all required positive source stencils; the frozen spectator can be the original reflected free one. Use \(A_{\rm g}\) equal to the actual good-only Pf anchor of that proof, so \(\|A_{\rm g}^{-1}\|\le CN\), \(\Lambda\le C|H|\) for its hot set H including physical Pf-zero configurations, its true pointwise good Pf product comparison holds, and the integrated hot cost is controlled by the actual compact Gaussian tail. The ratio on the right above is then \(O(1)\) on the same cofinal growth regime: use the actual good product denominator and sum the hot subsets with weight \(e^{C|H|}\). Thus contact-null absolute forms are \(O_P(L e^{-cR})\) over the **entire actual signed Pf conditional mixture**, not merely good configurations or one contraction. The reflected free comparator of that packet is exactly null on these mixed terms, so this is a null-aware **absolute** comparison in that conditional family. Combining with its existing general comparison on the remaining finite polynomial supplies a null/non-null split without inventing any universal RP Gram lower. It is not a comparison to the fully ambient positive half-Gram auxiliary when that auxiliary changes near the source interval or its normalization is unknown.

Exact replay \`check_overlap_B02_inverse_free_null_wick.mjs\` tests 2,160 integer identities using the full ordered Berezin algebra: signed contact formula, exactly contact-null replacement, and paired finite-rank Pf coefficient orientation, including 240 singular candidate matrices and 329 nontrivial contact examples. It verifies the algebraic identity rather than the actual ambient normalization. No B02/score closure.