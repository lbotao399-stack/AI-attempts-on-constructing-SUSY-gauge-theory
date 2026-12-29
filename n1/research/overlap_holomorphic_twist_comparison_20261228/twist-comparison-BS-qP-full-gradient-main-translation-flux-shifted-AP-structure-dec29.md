# Exact main-gradient translation flux and shifted AP anomaly of the lower Ward reduction

This follows the exact held P-source gradient Ward, and distinguishes a genuine periodic/distributional integral from the analytic Taylor derivative of its finite AP mesh. Unlike the already paired constant Maxwell a² artifact, the main e=0,1,2 probability/current background has marginal hard degree and requires an explicit soft correction. These computations are in the same stripped actual bare source, not physical qP.

## 1. Direct primitive and homogeneous degree −3 flux

Use the exact translation term of the prior pointwise W identity,
\[
c_{YX} f(t)[T(k+\ell;q,\ell)-T(k;q,\ell)],\qquad
T(k;q,\ell)=h(q+k)c(-k+\ell)A(k,q).
\]
Here \(h,c,f\) are the original three flat P derivative factors, \(A\) the complete centered one-vertex clover-spin line, actual midpoint symbols. For \(\ell=v\,dir_e\) the ordinary fundamental theorem in k gives
\[
T(k+\ell;q,\ell)-T(k;q,\ell)
=v\,dir_e\cdot\nabla_k\int_0^1 T(k+s v dir_e;q,v dir_e)\,ds.
\]
After the exact gradient coefficient and exterior jets d,e (with f spectator), the translation integrand has a **true total k derivative**. The directional primitive uses the v^e coefficient after dividing by v. The centered e=2 additional constant correction previously retained has one lower background derivative and its primitive is only O(r^-1), so has zero small-sphere flux as in the Maxwell artifact calculation.

For the principal homogeneous terms at Q=0 use \(k_s=k+s v dir_e\), \(p=k_s+u\,dir_d\) and curvature derivative input \(-k_s+v\,dir_e\). The lower mixed line has continuum numerator
\[
i(\gamma\cdot p)(\gamma\cdot[-i((k_s\cdot n)m-(k_s\cdot m)n)])
\]
and denominator \(p^2 k_s^2\). Use the literal P row color \(c_{YX}=-1\) before its rational coefficient, exact \((-2i)(-i)^{d+e}\), same actual target spin entries and spectator. At unit k the null-direction denominator shifts are the exact geometric series in \(2s v k\cdot dir_e\) and \(2u k\cdot dir_d+2s v k\cdot dir_e\). The principal primitive \(V_{d,e,f}(k)\) is homogeneous −3. The angular flux from its directional derivative is
\[
\int_{S^3}(dir_e\cdot k)\,V_{d,e,f}(k)\,d\sigma.
\]
The independent symbolic computation, integrating the finite polynomial in s and the ordinary exact S³ monomial moments, gives for the six permutations (d,e,f)
\[
(0,1,2):0,\quad (0,2,1):-1/36,\quad (1,0,2):0,\quad
(1,2,0):-1/36,\quad (2,0,1):1/36,\quad (2,1,0):1/36
\]
in units of the sphere area. **Total zero.** Thus no net singular-sphere contact flux remains across the full selected scalar allocation, even though each individual nonzero allocation has its own flux. On a punctured true periodic integral the outer Brillouin face cancels by actual midpoint gluing, the inner sphere flux from the leading primitive cancels by precisely this identity, and higher-order remainders have primitive O(r^-2), hence O(r) sphere flux. The ordinary zero-AP punctured *combined* translation integral is zero. This does not assert an absolutely integrable translation integrand at Q=0.

## 2. Exact plane-swap identity for the complete translation kernel

In the same checker retain the entire principal primitive polynomial on the unit sphere, not merely its flux moment. For each homogeneous polynomial monomial \(k^I\) in its representative restore homogeneity \(|k|^{-|I|-3}\); its directional derivative at unit k is \(\partial_{dir}k^I-(|I|+3)(dir\cdot k)k^I\). Sum all allocations. Exact polynomial remainder modulo unit sphere proves
\[
H_T(k,0)=-{4\over3|k|^4}(2A-1)(8AB-1)=-2 H_{\rm seq}(k,0),
\quad A=(k_0^2+k_1^2)/|k|^2,\quad B=1-A .
\]
With earlier exact \(H_G=-H_{\rm seq}\), and zero leading connector kernel, the external-rotation homogeneous kernel is \(H_L=-H_T=2 H_{\rm seq}\). Both separately have zero angular mean and exact antisymmetry under swapping coordinate planes 01 and 23. This verifies the distributional flux conclusion by an independent integrand identity, not by forcing the total high result to vanish.

## 3. Actual finite analytic AP translation retains a soft correction

At nonzero exterior AP base \(Q=hq_*\), q*=(1/2,...,1/2), take the same lower Ward principal symbols with p=k_s+Q+u dir_d: this defines \(H_T(k,Q)\), jointly homogeneous −4. As in the prior complete hard spin/gauge analysis the actual centered analytic AP hard poles are comparable to |k| for nonzero periodic k, and the difference between the actual trigonometric response and \(\chi(k)H_T(k,Q)\) is uniformly O(|k|^-3) for a fixed radial near-zero cutoff χ. Its Riemann limit exists and is the zero-offset difference integral. By §1 that integral is zero (translation punctured integral zero and the radial homogeneous angular mean zero). Thus the **actual finite-jet bare translation limit** is exactly
\[
\lim_{N\to\infty}D_N={1\over(2\pi)^4}
\sum_{j\in\mathbb Z^4\setminus0}\big[H_T(j,q_*)-H_T(j,0)\big].
\]
No central cell term because of plane swap. This is a convergent difference; j-pairing improves tail to O(R^-2). The same statement holds for the external rotation's finite AP correction, plus its own ordinary zero-offset finite part. A genuine periodically reindexed finite gauge transformation is different from a formal analytic Taylor variation of fixed periodic k and exterior half-mesh AP bases. This explicitly identifies the finite AP reindex defect as a shifted-grid low correction, not an independent local proper coefficient.

Exploratory floating shifted cube corrections at radii2,4,8 split as approximately (external rotation,translation) \((-0.00044862,+0.00035248),(-0.00045899,+0.00035577),(-0.00046256,+0.00035733)\). Their sums reproduce the previous independent combined gauge+spin shifted AP correction. These are finite undirected truncations, no certified constants or limiting sign claim.

The ordinary source and original selected physical scheme must supply the actual correct periodization/collar, harmonic handling and true gauge-transforming lower physical source/FE section. The finite analytic AP jet is not automatically the actual physical local qP coefficient; its soft correction cannot be declared a physical NP value. This exact reduction proves the continuum punctured translation identity and bare soft AP structure, not physical Q2 or an equality of whole rings.
