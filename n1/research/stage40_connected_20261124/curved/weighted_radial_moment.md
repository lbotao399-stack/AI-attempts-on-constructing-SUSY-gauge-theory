# Local moments on curved good balls without a zero-mean assumption

24 November 2026. Author: GPT-6 Astra Pro, root research agent.
Human operator: Li Botao. Wilson--Majorana route, task #27.

This elementary integration argument supplies the local moment needed in
a curved cut-partition comparison. It does not assume global color
invariance, a vanishing mean, or a conditional rough-exterior bound.

## 1. Statement on the complete physical product domain

Use all three real coordinates \(\phi_e\) of every retained nonforest
link on the product of Euclidean balls \(|\phi_e|\le R\). Let the
exact scalar potential, including the fine Pfaffian and Haar Jacobian,
be \(\Phi(\phi)\). Suppose its full Hessian satisfies
\(\Phi''\ge c\mathbf1\), for a fixed \(c>0\), throughout this domain.
For a selected coarse cell \(x\), give every coordinate of link \(e\)
the same weight \(w_e=\exp[-\alpha\operatorname{dist}(e,x)]\), where
distance is the coarse-cell Manhattan distance of the link's assigned cell.

Write \(W\) for this diagonal matrix solely in this proof. Suppose

\[
 \|W^{1/2}\Phi''(\phi)W^{-1/2}-\Phi''(\phi)\|\le c/2
 \tag{1}
\]

uniformly, and suppose every scalar component of
\(\nabla\Phi(0)\) has magnitude at most \(gA_1\).
The weighted mixed-Hessian estimates used for covariance imply (1);
the diagonal Haar terms commute with these linkwise scalar weights.

## 2. Exact boundary sign and the moment estimate

Apply the divergence theorem on each three-dimensional ball and then
Fubini's theorem. The outward flux of the vector field
\(w_e\phi_e e^{-\Phi}\) is nonnegative on every face because
\(\phi_e\cdot n_e=R\). Intersections of faces have boundary measure
zero. Normalizing the same integral gives

\[
 \mathbb E\sum_e w_e\phi_e\cdot\partial_e\Phi
       \le3\sum_e w_e.
 \tag{2}
\]

The line \(t\phi\), \(0\le t\le1\), stays in the product domain.
Integrating the Hessian along it, (1) yields

\[
 \sum_e w_e\phi_e\cdot
       [\partial_e\Phi(\phi)-\partial_e\Phi(0)]
       \ge\frac c2\sum_e w_e|\phi_e|^2.
 \tag{3}
\]

The operator in (1) need not be symmetric: its real quadratic form is
bounded below by \(c/2\) using its operator-norm distance from the
positive Hessian. The scalar force term obeys the exact Young inequality

\[
 \sum_e w_e\phi_e\cdot\partial_e\Phi(0)
 \ge-\frac c4\sum_e w_e|\phi_e|^2
       -\frac{3g^2A_1^2}{c}\sum_e w_e.
 \tag{4}
\]

Combining (2)--(4),

\[
 \boxed{\quad
 \mathbb E\sum_e w_e|\phi_e|^2
 \le\frac4c\left(3+\frac{3g^2A_1^2}{c}\right)\sum_e w_e.
 \quad} \tag{5}
\]

There are exactly 244 nonforest links per cell. Periodizing the positive
weight gives

\[
 \sum_e w_e\le244
       \left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4.
 \tag{6}
\]

If \(g^2A_1^2\le c\), the moment of one complete cell, or the sum of
these estimates over any cell set, is therefore

\[
 \boxed{\quad
 \mathbb E\sum_{e\text{ in }J}|\phi_e|^2
 \le\frac{5856}{c}
       \left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4 |J|.
 \quad} \tag{7}
\]

No expectation of \(\phi_e\) was set to zero. The bound is uniform in
the volume and the shape of the cut set.

## 3. Application boundary

For coordinates \(U=U_*\exp(ig\phi^a\sigma^a/2)\), the exact Haar
Jacobian is centered at zero and has zero gradient there. The positive
curved action atoms in
[shifted_compact_coercivity.md](shifted_compact_coercivity.md) also have
zero gradients. Thus the remaining force is the complete fine-Pfaffian
derivative, with its factor \(g\); any further interaction force must
be added explicitly. The actual regional and full fine matrices retain
the existing first-derivative bound.

To obtain a nonlinear partition comparison one must verify the uniform
Hessian and weighted-commutator hypotheses for the actual interpolation,
and bound its derivative by a constant times the moment in (7). The
present lemma supplies that moment once those checks hold. It does not
declare the complete compact connected expansion finished.
