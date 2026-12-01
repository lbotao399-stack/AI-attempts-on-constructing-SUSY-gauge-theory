# Rooted terminal caps with exact normalized source contacts

Use the literal fixed-depth tagged gauge path and normalized last-layer heat of the terminal-noise note. Condition on the fine history, all last tags, and terminal links outside a deterministic set \(S\) of \(k\) links. The selected terminal links \(V_e\) are still independent with density \(f_\kappa(V_e Q_e^{-1})\). No positivity of the fine Pfaffian is used. Fix relative caps
\[
 A_e=\{V_e=C_e w:\theta(w)\le r\},\qquad p_e=\int_{A_e}f_\kappa(V_eQ_e^{-1})\,dV_e.
\]
The centers \(C_e\) may depend on frozen data but not on any other selected \(V_f\). In particular, a fixed finite set of plaquettes can be constrained at once: select the union of their links, choose a terminal tree frame fixed by frozen data (or simply the identity in the current gauge), and take the \(C_e\) to be compatible pure-gauge link representatives there. Then every selected plaquette has angle at most \(4r\), without requiring disjoint plaquettes. A gauge-covariant choice can use any frozen reference field or the frozen tree frames in the patch; Haar rotations implement a change of frame. Another implementation selects one pivot per disjoint simple plaquette, with center determined by its three frozen partners.

Replace the final conditional kernel in these links by the product of \(1_{A_e}f_\kappa/p_e\). This is an auxiliary law, not conditioning the original signed theory on an unweighted event. For every saturated fine marked coefficient, including either off-diagonal shear and their mixed product, integrating the new factors still contributes exactly one on every frozen fine history. Consequently the resulting saturated coefficients have the *original* signed \(Z_m\) normalization, with no \(Z_{\rm abs}/Z_m\) comparison and no uniform lower bound on fine Pfaffians. This is true for undivided finite-degree coefficients even at fine Pfaffian zeros. It is also valid with finite single-slot source dependence in the predictors or centers if the cap normalization is chosen at that same source and the other kernels integrate to one.

## Cost and conditional local chart density

For \(r\le1\) the Haar cap mass is at least \(c r^3\). The original heat normalization in convention \(e^{-\kappa(1-\cos\theta)}\) is \(O(\kappa^{-3/2})\) for \(\kappa\ge1\), and its bare numerator is at least \(e^{-2\kappa}\) everywhere. Thus, uniformly in a completely rough fine history,
\[
 p_e^{-1}\le C(\sqrt\kappa r)^{-3}e^{2\kappa},\qquad
 \log\prod_{e\in S}p_e^{-1}\le 2k\kappa+3k\log(1/(\sqrt\kappa r))+O(k).
\]
At fixed \(k\), \(\kappa\asymp\beta\asymp\log N\), and \(r\asymp\sqrt{\log\beta/\beta}\), the worst correction is polynomial in \(N\), not an exponential-volume cost. This bound is not presumed useful for \(k\) growing as a power of \(N\).

After passing to \(w=C_e^{-1}V_e\), use the real unit-quaternion representation of SU(2): the heat exponent on a selected link becomes \(\kappa\langle w,t_e\rangle\) up to a constant, with \(t_e=C_e^{-1}Q_e\). For cap radius \(r\), the diameter of \(w\) in the ambient Euclidean norm is at most \(2r\). The density relative to normalized *uniform Haar on this cap* therefore lies between \(e^{-2\kappa r}\) and \(e^{2\kappa r}\), uniformly even if the predictor is antipodal. For \(k\) fixed, the log ratio is \(O(k\sqrt{\beta\log\beta})=o(\log N)\). This is a statement *after* local normalization, not a bound on the actual original chart probability.

## Local differentiated normalization

At each selected link work in the fixed \(w\)-cap; smooth dependence of \(C_e\) is included in \(t_e\). Set \(s_i(w)=\kappa\langle w,\partial_i t_e\rangle\) and \(s_{12}(w)=\kappa\langle w,\partial_{12}t_e\rangle\). If \(\mathbb E_c\) denotes this link's cap-normalized law, then the exact logarithmic first and mixed second responses are
\[
 \partial_i\log f_c=s_i-\mathbb E_c s_i,\qquad
 \partial_{12}\log f_c=s_{12}-\mathbb E_c s_{12}
                       -\operatorname{Cov}_c(s_1,s_2).
\]
In particular \(|\partial_i\log f_c|\le 2\kappa r\|\partial_i t_e\|\), and
\[
 |\partial_{12}\log f_c|
 \le 2\kappa r\|\partial_{12}t_e\|+
       4\kappa^2r^2\|\partial_1t_e\|\|\partial_2t_e\|.
\]
The two derivatives of the *kernel*, not its log, differ by the product of the two centered scores. Their expectation at fixed frozen data vanishes exactly. Two disjoint sets of capped links give zero mixed connected score *conditional on all shared ancestral data*, by the product law (mixed link parameters must be supported on disjoint caps). An ancestral covariance is not removed. For an observable depending on terminal links these contact terms are not zero individually and must be retained; if the observable is defined in absolute \(V\) coordinates, derivatives of \(V=C_e w\) also act on it. One may instead freeze \(C_e\) in the varied parameters to avoid moving-coordinate derivatives.

The result supplies exact source-preserving rooted charts and a local centered score estimate, not the terminal-body estimate at globally charted output. The complement is still governed by the original unrestricted tag history, and a fixed-output stress theorem may depend on all its links. Moreover localization of a general signed remainder that depends on terminal output does not follow from marginal equality for fine observables. The remaining precise gate is a rooted stress transport bound uniform over the unrestricted exterior, or a same-history bound on the shared-ancestry connected score; no continuum stress lower, complete SUSY Ward gate, or score is obtained.

