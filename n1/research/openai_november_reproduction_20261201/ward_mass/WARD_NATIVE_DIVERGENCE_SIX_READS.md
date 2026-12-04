# Exact Wilson divergence certificates for the native six-read heavy Ward test

Use the original signed Wilson–Majorana law at \(m=-1/2,\ \beta=4\log N\), on the original AP rectangle, with both arcs in each of the six input marks. Write \(W=e^{\beta V}\) where \(V=\sum_p \operatorname{Re}\operatorname{tr}(U_p)/2\); the constant removed from the lattice action is positive. Let \(Z(U)\) be the oriented unmarked Pfaffian polynomial. Let \(A_\sigma(U), B_\sigma(U), U_\sigma(U)\) now denote the **undivided raw** marked polynomials for the early dominant, late dominant and early minority, respectively. Their actual physical readings are \(\langle C\rangle_W/\langle Z\rangle_W\), where \(\langle\cdot\rangle_W\) averages against positive pure gauge \(W\), not \(|\operatorname{Pf}|\). This notation does not require pointwise positivity of any Pfaffian or mark.

To apply the [six-read clock theorem](WARD_HEAVY_SIX_DIAGONAL_CLOCK_SELECTION.md), take nonnegative upper early minority ratios \(r_\sigma^2\), lower late dominant ratios \(\ell_\sigma>0\), and upper late dominant ratios \(u_\sigma\). Only the following **nine** strict signed linear tests are needed:
\[
 Z,\quad A_\sigma,\quad r_\sigma^2 A_\sigma-U_\sigma,\quad
 B_\sigma-\ell_\sigma A_\sigma,\quad u_\sigma A_\sigma-B_\sigma .
\]
Here and below a test means a positive *pure gauge average of the entire raw expression*. Choose \(s_\sigma\ge u_\sigma^{1/h}\), \(g_\sigma\ge\max(1,\ell_{-\sigma}^{-1/h})\), using outward intervals. The lower early minority comparisons in a two-sided compact-reference table are unnecessary: no formula for \(X_\sigma,Y_\sigma\) uses them. The nine tests are eight marked contrasts plus one vacuum; there are still only six distinct marked inputs. Reversing the Pfaffian orientation globally reverses all raw tests; fix the original physical orientation once. The target physical Ward numerator still uses independent histories; only the *input contrasts* are evaluated on a common set of link variables.

## A deterministic native estimator with exact mean and pointwise error

Use left multiplication by the three imaginary unit quaternions on link \(e\), giving skew Haar derivatives \(D_{ea}\). Define
\[
 L_\beta f=\sum_{e,a} \bigl[D_{ea}^{\,2}f+
       \beta(D_{ea}V)(D_{ea}f)\bigr].
\]
For every smooth real \(f\),
\[
 \int W L_\beta f\,dH=\int\sum_{e,a} D_{ea}(W D_{ea}f)\,dH=0.
\]
Consequently the mean of each original signed raw contrast \(C\) is enclosed **without evaluating the gauge partition or any signed exterior sample** by
\[
 \min_{U\in SU(2)^{E}}(C-L_\beta f)(U)\ \le\ \langle C\rangle_W\
 \le\ \max_{U\in SU(2)^{E}}(C-L_\beta f)(U).
\]
The \(\beta D V\) term must be retained; subtracting only the Haar Casimir is invalid for the physical Wilson measure. Boundary/AP sign conventions are all retained in \(C\) and do not enter the pure-gauge integration by parts. In quaternion coordinates every coefficient operation except the scalar \(\beta\) is polynomial differentiation, if \(C\) is given by its Grassmann/cofactor polynomial or an expression for it. Each differentiated potential uses only the plaquettes touching that link. An ansatz \(f\) supported on a set of links creates new dependencies only through its incident plaquettes; admissible symmetric superpositions of small-support polynomials can therefore be tested first.

### Finite replay, including transcendental stiffness

Let \(\beta_L<4\log N<\beta_H\) be rational interval endpoints. For a polynomial ansatz and a proposed lower bound \(c>0\), certify both endpoint polynomials
\[
 C-L_{\beta_i}f-c
 =\sum_j s_{ij}^2+\sum_e h_{ie}(\lVert q_e\rVert^2-1),
 \qquad i=L,H,
\]
where allowing rational nonnegative multipliers on the squares is harmless. Exact coefficient replay proves nonnegativity on the original links, and affinity in \(\beta\) proves the intended bound at the actual stiffness. Numerical guesses for ansatz and Gram matrices are not proofs. If the source conventions require real algebraic coefficients, use certified rational enclosures for them as well, or check the identities over their ordered exact field.

### Completeness at fixed cutoff

Every **strictly** positive original contrast at a fixed finite rectangle admits this certificate with a sufficiently narrow stiffness interval. On the compact connected product of round 3-spheres, \(L_\beta\) is uniformly elliptic, symmetric against \(W\,dH\) and has only the constants in its kernel: its Dirichlet form is \(-\sum\int W|D_{ea}f|^2\). By the elliptic Poisson theorem, the smooth centered polynomial \(C-\langle C\rangle_W\) has a smooth real solution \(f_*\) to \(L_\beta f_*=C-\langle C\rangle_W\). Polynomial restrictions approximate \(f_*\) in \(C^2\) (truncate its spherical harmonic expansion on the finite product, then approximate the finitely many coefficients rationally). Thus one can make \(C-L_\beta f\) uniformly positive by a rational margin. Strictness also persists at both rational stiffness endpoints for sufficiently narrow enclosure. The sphere equalities define an Archimedean quadratic module in the quotient: \(E-\sum_e\lVert q_e\rVert^2=0\). [Putinar’s Archimedean Positivstellensatz](https://iumj.org/article/3638/cite/) yields finite SOS representations for the remaining strictly positive endpoint polynomials. Rational replay can be arranged by subtracting a smaller positive margin, reserving a small identity Gram component in a sphere-monomial basis (a positive multiple of \(\sum_e\lVert q_e\rVert^2\) is constant on the product), then approximating a positive definite Gram in the rational affine coefficient space. More explicitly, for degree \(d\) use \((1+\sum_e\lVert q_e\rVert^2)^d\), constant modulo the sphere ideal and admitting a diagonal Gram strictly positive on every monomial of degree at most \(d\); choose its coefficient after a real SOS representation for the polynomial with an extra positive constant removed. Sphere-ideal auxiliaries can be included in the same rational affine system.

This is a convergent proof search for the strict six-read thresholds at finite \(N\), not evidence those thresholds hold. In particular, no useful degree bound, polynomial-cost algorithm, measured native contrast, or uniform heavy sign follows from ellipticity. At large \(N\), the raw propagated marks can be exponentially small; a useful ansatz must be constrained and verified at the actual raw contrast scale, not a compact proxy. The exact identities below check signs of the Wilson drift and shared-link coupling on elementary polynomial controls, not any physical lattice mean.

[Exact narrow replay](check_ward_native_divergence_six_reads.mjs).

### Keep native Pfaffian/cofactor circuits compressed

The finite replay need not emit all global monomials of a Pfaffian. For any **division-free** finite polynomial circuit representing the complete original raw mark (or a grouping of source terms), attach one auxiliary real variable for each gate and its defining add/multiply equality. The graph over the product of spheres is uniquely defined; use recursively valid bounds for the intermediate gate magnitudes to add a redundant rational ball inequality to the quadratic module. Use the same lift for a factored \(f\) ansatz and its tangent derivatives. Positivity of the residual on the original spheres is then equivalent to positivity on this compact circuit graph, and an Archimedean SOS certificate on the graph can be replayed gate by gate. A Grassmann construction or fraction-free polynomial arithmetic can be used to build the mark circuit; a formula with an inverse or a pivot denominator must instead add a verified nonzero chart and handle its complement separately. The transfer criterion itself imposes no invertibility of individual precisions.


## Alternate nine-contrast certificate for the reflected interpolation

The [reflected interpolation](WARD_HEAVY_REFLECTED_INTERPOLATION.md) can use the same finite replay with the late lower tests replaced by balance tests. Use the vacuum, both early majors, both upper minority contrasts, both upper late contrasts, and \(A_+-\ell A_-,\ u A_- - A_+\) for chosen balance bounds \(0<\ell<u\). Actual raw scales are retained across spins; \(U_\sigma\) and \(B_\sigma\) enter only through upper comparisons. The same Poisson and quotient certificate applies to each linear contrast.
