# Full uncut electric-clover sources in the original signed thermal trace

Use the original compact Wilson–Majorana thermal state, homogeneous real mass \(m\) in a compact interval \(I\subset(-1,\infty)\), \(\beta=4/g^2\ge1\), and periodic spatial and antiperiodic temporal fermion boundaries. All source rows are in the original canonical four-component and three-color normalization. The bracket has the unchanged signed vacuum partition. For a spatially smeared electric clover–Majorana row \(\mathcal E_{i,r}(t)\), whose spin matrix is fixed and whose spatial spinor row norm is \(\|r\|_{\ell^2}\), one has
\[
 |\langle \mathcal E_{i,r}(t)\mathcal E_{j,s}(t')\rangle_m|
 \le C_I\beta^{-1}\|r\|_{\ell^2}\|s\|_{\ell^2}
 \tag{1}
\]
if the two cyclic time gaps are at least two lattice steps. Both electric clovers use their four original leaves and both original coherent Majorana halves. One or both electric clovers may be replaced by a magnetic clover, with the same estimate. The bound also applies after fixed spin contractions and finite sums such as the original Ward channels.

More generally, for a fixed finite ordered word of such curvature–Majorana sources, with cyclic gaps at least two lattice steps and at least a positive fraction \(\sigma\) of the temporal period, the absolute value of its normalized coefficient is at most
\[
 C_{I,r_0,\sigma}\,\beta^{-1}\prod_{i=1}^{r_0}\|r_i\|_{\ell^2},\qquad r_0\ge2.
 \tag{2}
\]
Additional bounded gauge-invariant slice operators are allowed with their operator norms and the fractional gain described below. These are statements for distinct separated source anchors. The fine clovers are dimensionless; a physical \(a^{-2}\) curvature rescaling attaches an additional factor \(a^{-2}\) per such source. A physical spatial gluino smear alone uses \(r_i(x)=a^{3/2}f_i(x)\), so \(\|r_i\|_{\ell^2}^2=a^3\sum_x\|f_i(x)\|_2^2\).

## Exact source placement and thermal moments

Use the exact [electric-difference source identity][difference]. In temporal gauge, the vector of the electric plaquette in the gap from \(U\) to \(V\), based at the initial vertex of a spatial bond \(\ell\), is the coefficient of the kernel mark \((2/\beta)X_\ell^a K\), with \(X_\ell^a\) the corresponding left derivative. The right derivative on the reverse spatial endpoint has the same Casimir. In the canonical coherent map an initial-endpoint creation row marks the local density by \(F C_+\), and a final-endpoint annihilation row by \(C_-F\). The bare canonical operators \(C_\pm\) commute with the scalar gauge convolution and the gauge differential. Thus an aligned leaf is exactly the gauge-singlet midpoint operator
\[
 J_{r,\ell}=(2/\beta)\sum_{x,a} C_{x,a}(r) X_{\ell(x)}^a
\]
in the positive representation \(T'=K^{1/2}vF K^{1/2}\). Orientation signs are those of the original oriented leaf word.

The other coherent half is moved to the aligned face on the opposite time side of its source slice. The difference of the two electric face vectors, both based at the common site, differentiates the product of the adjacent Wilson gauge factors with respect to their shared spatial link. Haar integration by parts makes that difference an exact slice multiplication by \(-2\beta^{-1}X^a(vF[r\lambda^a])\), normalized by the two half densities. This identity is in the original gauge variables and applies across the thermal seam. Its spatial Wilson derivative part is a linear CAR row whose squared norm is bounded by \(C\sum_x \|r(x)\|_2^2\) times the corresponding adjacent spatial plaquette prices. More precisely the \(x\)-th contribution is bounded by \(C\|r(x)\|_2^2\sum_{p\ni\ell(x),\mathrm{sp}}(1-\operatorname{tr}U_p/2)\). Its Fock derivative part is \(O_I(\beta^{-1}\|r\|_{\ell^2})\) in operator norm, by the finite-rank normalized derivative of the canonical density and exponential CAR localization of the resulting odd rows. Hence each local correction has both thermal operator quadratic means bounded by \(C_I\|r\|_{\ell^2}^2/\beta\). It also has pointwise norm at most \(C_I\|r\|_{\ell^2}\), by compactness of the spatial force and the same CAR row estimate. This translates both coherent halves of all leaves. No derivative hits a different mark when the original anchors have cyclic time separation at least two and the other marks are of the indicated slice-local or adjacent-face form.

For an aligned orientation, link Casimirs commute with the complete midpoint operator, since bare Fock fields are independent of the gauge coordinates. Fields at different sites anticommute and their link derivatives commute. Consequently the cross-site anticommutators vanish, and a direct on-site squared norm bound gives
\[
 J_r^\dagger J_r+J_rJ_r^\dagger
 \preceq \frac{C}{\beta^2}\sum_x\|r(x)\|_2^2(\nu_{\ell(x)}^2-1).
 \tag{3}
\]
Let \(\rho=(T')^{N_t}/Z_m\). The [uncut boundary moment theorem][capping] gives \(\mathbb E_m\nu_\ell^2\le C_I\beta\), and for every fixed \(p\ge2\) it gives \(\mathbb E_m(\nu_\ell/\beta)^p\le C_{I,p}/\beta\). Since the Casimirs in (3) commute with \(J_r\), take powers inside each joint irrep block, then use scalar Jensen with weights \(\|r(x)\|_2^2/\|r\|_{\ell^2}^2\). This gives
\[
 \operatorname{Tr}\rho |J_r|^p,\quad
 \operatorname{Tr}\rho |J_r^\dagger|^p
 \le \frac{C_{I,p}}\beta\|r\|_{\ell^2}^p .\tag{4}
\]
A magnetic clover at a slice has the same bound, from its bounded pointwise operator norm and its \(O_I(\beta^{-1})\) thermal squared norm in the positive signed-state spatial marginal. The local electric-difference corrections have the same higher moment bound by their quadratic mean and the pointwise bound above.

For using a slice operator \(A\) in the midpoint representation, let \(M=(vF)^{1/2}\) and take the polar unitary \(U\) of \(K^{1/2}M=(T')^{1/2}U\). The operator \(K^{1/2}M\) is injective with dense range on the physical space, so this is a unitary between the equivalent two transfer representations. The slice mark has the exact form \((T')^{1/2}U A U^\dagger(T')^{1/2}\) in that representation, and the two extra half powers belong to its adjacent time gaps. Its thermal moments are unchanged by the unitary. Midpoint marks sit at one of the two adjacent half steps. All expanded words keep their original order and have positive gaps for the stated separated anchors. With two marks the ordinary eigenbasis Cauchy–Schwarz, followed by scalar Hölder on the matrix entries, bounds the trace by the two thermal quadratic means. This proves (1), uniformly even when the two gaps are small positive fractions of the period.

## Schatten estimate for separated ordered words

Consider an expanded term expressed with normalized trace
\(\operatorname{Tr}(\rho^{a_{r_0}}A_1\rho^{a_1}A_2\cdots\rho^{a_{r_0-1}}A_{r_0})\), where \(a_i\) is the gap after its \(i\)-th mark divided by \(N_t\). They sum to one, remain positive, and are at least \(\sigma/2\) after the half-step displacements. For each mark set \(s_i=a_{i-1}/2\), \(t_i=a_i/2\), \(1/p_i=s_i+t_i\), with cyclic indices. Then \(p_i\ge2\), \(p_i\le2/\sigma\), and \(\sum_i1/p_i=1\). Write each gap as the pair of adjacent half powers. Schatten Hölder bounds the trace by the product of \(\|\rho^{s_i}A_i\rho^{t_i}\|_{S_{p_i}}\).

For positive trace-one \(\rho\) and \(p\ge2\), the Araki–Lieb–Thirring trace inequality gives the positive endpoint estimate
\[
 \|A\rho^{1/p}\|_{S_p}^p
  =\operatorname{Tr}(\rho^{1/p}A^\dagger A\rho^{1/p})^{p/2}
  \le\operatorname{Tr}\rho |A|^p .
\]
Applying it to the adjoint gives \(\|\rho^{1/p}A\|_{S_p}^p\le\operatorname{Tr}\rho |A^\dagger|^p\). Interpolate these two endpoints in the strip for \(\rho^{z/p}A\rho^{(1-z)/p}\); the imaginary powers are unitary on the support of \(\rho\). For \(s+t=1/p\) this gives
\[
 \|\rho^s A\rho^t\|_{S_p}
 \le (\operatorname{Tr}\rho|A^\dagger|^p)^s
       (\operatorname{Tr}\rho|A|^p)^t .\tag{5}
\]
The inequality applies to the unbounded midpoint insertions by first restricting every marked link to bounded irrep labels. They commute with those restrictions, and (4) implies convergence at the two one-sided Schatten endpoints by the same positive trace bound, then convergence in (5). At fixed lattice and coupling the truncated kernel derivatives converge to the original derivatives by absolute factorial convergence of the Wilson character expansion. Thus the Schatten limits are the actual ordered source coefficients.

Each curvature mark gives \(C_{I,p_i}\|r_i\|_{\ell^2}\beta^{-1/p_i}\) from (4)–(5), while a bounded slice insertion gives its operator norm. The moment constants can be bounded uniformly on \(2\le p_i\le2/\sigma\), for example by comparing powers with the endpoints below and above one for \(\nu/\beta\). When every mark contains one clover, the powers sum to \(\beta^{-1}\), proving (2). If some insertions are instead bounded slice operators, the gain is \(\beta^{-\sum_{i\,\mathrm{clover}}1/p_i}\), for each term with its actual displaced gaps. The result supplies separated fixed-degree controls. Coincident contact coefficients and bounds uniform in the full exterior source degree remain separate.

[capping]: signed_closed_flux_capping.md
[difference]: signed_thermal_electric_difference.md
