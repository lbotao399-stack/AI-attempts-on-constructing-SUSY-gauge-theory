# Localizing native exterior mediation to two boundary-shell responses

Use the original positive strict-strip primitive law, including the actual Wilson action, charge structure, orientation restoration, AP seam and flags. Let \(X,Y\) be two primitive collars carrying nonnegative localized tilts \(f(X),g(Y)\) from RG_NATIVE_RELATIVE_MASS_COLLAR, and \(E\) the actual complementary primitive exterior. Write \(\phi(E)=\mathbb E[f\mid E]\), \(\psi(E)=\mathbb E[g\mid E]\). RG_NATIVE_CONDITIONED_COLLAR_SWAP relates the actual pressure cross ratio to \(\mathbb E[\phi\psi]/(\mathbb E f\,\mathbb E g)\), retaining its own error. Here we reduce that exterior-mediated term without replacing the joint exterior by independently drawn boundaries.

## Conditional compression to shells

Keep disjoint primitive shells \(S_X,S_Y\subset E\) of width \(b\) around and outside the two collars. For X, fix the shell S and let Z contain **all** remaining primitives except X and S, including Y. Check at the level of the donor blocks that altering X and Z changes precision additively on disjoint row and column halos U,V; their distance is at least \(b\) less the corresponding dependency ranges. No local Wilson, tag or seed density factor may depend jointly on X and Z across that shell. This is an original support condition, not an independence assumption or a change to the law of Z.

At any fixed shell, an admissible physical rectangle \((x,z),(x',z),(x,z'),(x',z')\) then satisfies the oriented Pf determinant bracket of RG_NATIVE_CONDITIONED_COLLAR_SWAP. Put \(d=\operatorname{dist}(U,V)\), \(h\asymp\beta^{-1}\), \(\alpha=c/\max(\beta,L)\), \(D=\|\Delta_U\|\|\Delta_V\|\). Its log error bound is
\[
 \kappa_X=\frac{C h^{-1}D\sqrt{|U|\,|V|}\,e^{-2\alpha d}}
 {2(1-4h^{-2}D e^{-2\alpha d})}
\]
when the denominator is positive. This holds for arbitrarily large admissible remote changes: even the volume bound \(|V|\le N^4\) allows any inverse-polynomial error with \(b=C_1\max(\beta,L)\log N\) for sufficiently large \(C_1\), provided the change norms have uniform polynomial bounds and disjoint shells of this width fit. The displayed prefactor uses the original heat diagonal; the operator-only estimate is still polynomial. This does not cover formal precision substitutions outside the admitted law.

Let \(\phi_S=\mathbb E[f\mid S_X]\), \(\psi_T=\mathbb E[g\mid S_Y]\). If the X/Z supports at each shell are Cartesian, integration of the bracket gives \(\mathbb E[f\mid S_X,Z]\in e^{\pm\kappa_X}\phi_S\); then condition on E, which is a subcollection of \((S_X,Z)\). The same applies to \(\psi\). Thus
\[
 e^{-(\kappa_X+\kappa_Y)}\le
 \frac{\mathbb E_E[\phi(E)\psi(E)]}
 {\mathbb E_{S_X,S_Y}[\phi_S(S_X)\psi_T(S_Y)]}
 \le e^{\kappa_X+\kappa_Y}.
\]
This reduces to the **joint native shell law**, not to two independently sampled shells. It still requires native conditional expectations on the shells; fixed exterior evaluations do not generally equal them.

## Non-Cartesian flags: integrated tilted tails suffice

There is also a quantitative reduction without Cartesian flags or a uniform per-shell tail bound. At fixed s use the density \(p_s(x,z)\) under the primitive product reference. For any nonnegative tester \(w(s,z)\), define two global augmented weights
\[
 A=d\nu(s)\,f(x) w(s,z)\,p_s(x,z)p_s(x',z')\,dx\,dz\,dx'\,dz',
\quad
 B=d\nu(s)\,f(x) w(s,z)\,p_s(x,z')p_s(x',z)\,dx\,dz\,dx'\,dz'.
\]
Here \(\nu\) is the actual shell marginal, and both replicas share s. Their totals are exactly \(I_A=\mathbb E[fw]\) and \(I_B=\mathbb E_S[\mathbb E(f\mid S)\mathbb E(w\mid S)]\). If good rectangles have four admitted physical corners and bracket at most \(\kappa_X\), and \(b_A,b_B\) are the complementary probabilities under normalized A and B, then restricting both weights to the good rectangles yields
\[
 e^{-\kappa_X}(1-b_B)\le I_A/I_B\le e^{\kappa_X}/(1-b_A).
\]
This remains valid with support zeros off the good set; a side with a zero denominator offers no upper bound. In particular no uniform over-s tail estimate is needed.

First apply this with \(f(X)\) and \(w=\psi(E)\): the tower property yields \(I_A=\mathbb E[\phi\psi]\), \(I_B=\mathbb E[\phi_S\psi]\). Then apply with \(g(Y)\) and \(w=\phi_S(S_X)\), comparing to \(\mathbb E[\phi_S\psi_T]\); the tester is measurable outside Y. The two lower factors multiply, as do the two upper factors. Thus the four specific tilted tail probabilities replace any rectangular-support assumption. An untilted estimate of a bad exterior event does not bound these tails.

For a measurement, draw an actual shell pair, then separately draw from the native conditional law given *each matching shell value*, with independent conditional simulation noise (or integrate those conditional laws). The product's expectation is the reduced numerator; single-tilt means stay unchanged by tower. Keep the original conditional-swap, compression and signed-restoration errors. This can reduce responses to shell data and removes no exterior covariance by fiat. For example, take two perfectly correlated shell bits and draw the inner bits independently conditional on their own shell via a strictly positive independent channel. Every fixed-shell swap has factor one, yet the shell responses have nonzero covariance. Still required: the real shell joint covariance and, on irregular supports, the two weighted bad-tail pairs. No pole, Ward sign or score closure follows.

Exact replay: 6,656 integer comparisons of conditional and global tilted swap weights, non-Cartesian good support, and surviving joint shell covariance. No gauge sample is represented by these finite algebra fixtures.
