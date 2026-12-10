# Actual link-current feasibility for chiral phase quadrature

Use the same exact zero-energy Schur complement and fixed, balanced, chirality-invariant low projector as in the preceding chiral Schur note. Work in its collar-weighted chiral off-diagonal coordinates. This gives an exact test for a sufficient determinant criterion, not a proof that the test succeeds on typical native fields.

Let \(T_0\) be the normalized chiral baseline. The Kramers structure allows an abstract relative phase isometry \(J_*\) satisfying \(\mathrm{Herm}(T_0^*J_*)=0\): take a quaternionic singular-value decomposition \(T_0=U\Sigma V^*\), and set \(J_*=U K V^*\) for quaternion-linear anti-Hermitian unitary \(K\) commuting with \(\Sigma\), for instance the same imaginary quaternion on each singular pair. Multiplying a complex matrix by the scalar \(i\) is not in general quaternion-linear. Neither choice is a claim that link edits realize that derivative.

Fix a genuine edit support. For every selected actual link \(\ell\) take the real angular components \(a=1,2,3\), collar factors \(d_\ell>0\), and exact chiral derivative matrices \(K_{\ell a}\) of the marked Schur complement. Define \(J(v)=\sum_{\ell,a}d_\ell v_{\ell a}K_{\ell a}\) for \(\|v_\ell\|_2\le1\). For \(j>0\) and \(e\ge0\), the two inequalities
\[
\mathrm{Herm}(J_*^*J(v))\succeq jI,\qquad
\mathrm{Herm}(T_0^*J(v))\succeq-eI
\]
are feasible if and only if, for all positive quaternion-linear Hermitian matrices \(X,Y\) on the incoming chirality,
\[
\sum_\ell d_\ell
\left\|\left(\mathrm{Re\,Tr}[(J_*X+T_0Y)^*K_{\ell a}]\right)_{a=1}^3\right\|_2
\ \ge\ j\,\mathrm{Tr}X-e\,\mathrm{Tr}Y .
\]
Use a consistent complex trace (counting both members of each Kramers pair) in all pairings. Indeed the attainable Hermitian pairs form a compact convex set. The set minus the product of PSD cones is closed: for a converging sequence of differences, pass to a convergent subsequence of the compact first term, and use closedness of the cone for the second. Membership of \((jI,-eI)\) is equivalent by real separation to the displayed inequality. Any separating functional with finite support on this downward set must have both dual matrices PSD. The support of each actual link ball is exactly its three-current Euclidean norm; the result never replaces one link by independently controllable rank-one variations.

From the first inequality \(s_{\min}(J(v))\ge j\) by Cauchy–Schwarz against the isometry \(J_*\). From the second, \((T_0+\rho J)^*(T_0+\rho J)\succeq(\rho^2j^2-2\rho e)I\). Thus for \(e\le\rho j^2/4\), the real contour test has the margin needed to absorb the genuine Schur remainder of order \(\rho^2/u\) when \(\rho\ll uj\). This formulation does not require full approximation of \(J_*\), only the indicated positive cones. It leaves full hard determinant comparison and native seed prevalence as separate tasks.

**A necessary obstruction from a reducible background.** If the adjoint transports preserve a common oriented neutral line, the background Wilson resolvents and the overlap operator split neutral and charged. Use a spectral low projector that respects this split, and a color-scalar collar mark. Each first-order angular generator sends a neutral line vector to its perpendicular charged plane, so the neutral-to-neutral block of the Wilson derivative is zero. The derivative of the matrix sign (the two endpoint resolvents are split at the derivative base) and the derivative of the exact Schur complement preserve this zero neutral-to-neutral block. For the latter use \(S'=E^*A'E\), where the graph embedding \(E\) is color split at the base. It follows that the actual chiral matrix maps the neutral incoming subspace into the charged outgoing subspace. If the former has larger dimension, every \(J(v)\) is singular. This is independent of the number of edited links and does not rely on translation invariance. It is a pointwise obstruction, not a statement of measure for reducible fields or their neighborhoods.

An ambient bound on the dual currents of the true irreducible low modes is still missing. The collar and sparse leverage estimates alone do not imply it.
