# A stable native paired Pfaffian chart through nearly singular references

Input: private draft #268 at 655b56d4ae231fda80948e4181f50db5171b6fc7. Keep an arbitrary fixed original Wilson exterior, AP seam, oriented skew matrix and complete raw source polynomial. Combine [the paired fiber](WARD_NATIVE_PAIRED_GREEN_HAAR_FIBER.md) with [quadratic selected-solve recovery](WARD_SELECTED_SOLVE_QUADRATIC_CERTIFICATE.md), but do not invert a poorly conditioned full reference. This result concerns approximation and stability on a common exterior; it does not assert how often a small residual chart is available under the sampled exterior.

Use any fixed oriented invertible congruence \(O\) on reference coordinates, and retain an even-dimensional block of potentially small modes. Write
\[
 O^\top M_0O=\begin{pmatrix}A&C\\-C^\top&D\end{pmatrix},\qquad
 O^\top U=(U_g,U_b)^\top ,
\]
where only the even-dimensional skew block \(A\) must have a certified singular floor \(a>0\). No invariance of the chosen blocks or bound on \(C,D\) is required. The rotation may depend on the frozen exterior but not the integrated pair. For instance a near-null subspace may be retained rather than eliminated. At each field put \({\cal M}=\left(\begin{smallmatrix}M_0+UBU^\top&Z\\-Z^\top&K\end{smallmatrix}\right)\), with an even number of attached source legs, including their exact original coefficient signs. Here \(B,Z,K\) vary polynomially on the quaternion pair; one expands a nonseparable marked source in the stipulated original sum and applies the construction termwise. Source coefficient extraction is not replaced by attaching arbitrary pins.

Order all indices as good, retained, sources, and two auxiliary groups of size \(r=\operatorname{cols} U\). Define
\[
 J=[C,\ Z_g,\ 0,\ U_g],\qquad
 L=\begin{pmatrix} D&Z_b&0&U_b\\-Z_b^\top&K&0&0\\0&0&B&I_r\\-U_b^\top&0&-I_r&0\end{pmatrix},
 \qquad S=L+J^\top A^{-1}J,
\]
where \(Z_g,Z_b\) are the corresponding rows of \(O^\top Z\). Exact signed Pfaffian elimination gives
\[
 \operatorname{Pf}{\cal M}
 =(\det O)^{-1}(-1)^{r(r-1)/2}\operatorname{Pf}A\ \operatorname{Pf}S .
\]
Indeed the auxiliary \(H_B=\left(\begin{smallmatrix}B&I_r\\-I_r&0\end{smallmatrix}\right)\) is invertible with lower-right inverse block \(B\) and constant Pfaffian \((-1)^{r(r-1)/2}\). Eliminating it implements the original update; eliminating \(A\) first gives \(S\). The retained block \(D+C^\top A^{-1}C\) is not divided out, so reference and updated zeros are both allowed. The reduced dimension is the retained dimension plus the original source count plus \(2r\). For two direction-fixed native hops \(r\le24\). If a large retained block is needed there is no promised efficiency.

## Field-uniform approximation without a Pfaffian floor

Choose one fixed exact column basis \(J_0\) for all polynomial coefficients of \(J\) on this exterior and write \(J=J_0V\). Let \(X\) approximate \(A^{-1}J_0\) with original skew residual \(R_0=J_0-AX\). Set \(Q_0=J_0^\top X-X^\top R_0\), the exact skew quadratic-recovery approximation. Then
\[
 S_0=L+V^\top Q_0V,\quad
 S-S_0=V^\top R_0^\top A^{-1}R_0V.
\]
For any fixed diagonal positive scaling \(D_s\) of the reduced coordinates (e.g. separating source pins from vacuum rows), write \(S_s=D_s S_0D_s\). On the specified pair fiber
\[
 \|D_s(S-S_0)D_s\| \le \eta:=a^{-1}\|R_0\|^2\sup\|VD_s\|^2 .
\]
All norms here are complex Euclidean operator norms; transpose is not replaced by conjugate transpose. Choose outward bounds on the scaled retained matrix, residual and basis factors. The coefficient array \(Q_0\) may additionally be enclosed and its rounding error added to this scaled perturbation. Bounds from multiple source terms are added linearly after recovering their individual original signs, or one may certify the combined polynomial directly.

For a complex skew \(2d\)-matrix \(Q\), let \(s_j(Q)\) be its \(d\) paired singular values, counted once per pair. If \(\|E\|\le\eta\) with \(E\) skew, then
\[
 |\operatorname{Pf}(Q+E)-\operatorname{Pf}Q|
 \le \eta \sum_{i=1}^d\ \prod_{j\ne i}(s_j(Q)+\eta).
\]
In unitary skew block form, the only first-order Pfaffian changes pair the two coordinates in a common block: their coefficients are products of all other canonical entries. Each perturbation entry has absolute value at most \(\|E\|\); the unitary determinant phase does not affect absolute values. This derivative argument includes singular \(Q\) by the polynomial formula; Weyl singular-value bounds along the segment and integration give the displayed estimate. In particular one may use \(d\eta(\|Q\|+\eta)^{d-1}\); the paired singular value bound can instead be substantially smaller when several directions remain nearly null. Divide the result only by \(\det D_s\) and multiply by the oriented good-block prefactor (include its own certified arithmetic interval if not exact). The bound controls an absolute perturbation, not a relative error obtained by dividing by a cancellation-prone raw result.

For the [exact proposal-weight local pair](WARD_NATIVE_PROPOSAL_PAIR_LIKELIHOOD.md), if two real marks \(F_i,\widehat F_i\) have error at most \(e_i\) on this pair, the pure-gauge conditional law \(M_\ell\) has
\[
 |M_\ell(F_i-\widehat F_i)|\le e_i,\quad
 |M_\ell(F_iF_j-\widehat F_i\widehat F_j)|
 \le e_i M_\ell(\widehat F_j^2)^{1/2}
   +e_j M_\ell(\widehat F_i^2)^{1/2}+e_i e_j .
\]
This follows by expansion and scalar Cauchy–Schwarz. More efficiently apply it to a combined signed contrast with a bound for that polynomial. Multiply the mean and second-moment bounds by their *respective* exact positive local likelihood budgets at \(\ell=1,2\); keep later exterior errors and the true oriented vacuum separate. This gives a local solver-to-mark certificate at the actual conditional RMS. It does not supply an exterior-weighted sign, an AP propagated variance bound relative to its mean, or a proof of actual reference singular floors.

[Exact replay](check_ward_native_paired_singular_chart.mjs).
