# Local form control implies noncontact D05 shape on the native charged law

Pin: main ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d. Uses the original massless AP overlap, original charge-four reduced-Pfaffian law, and original fixed source profiles. This supplies a localization criterion, not an estimate that typical rough configurations satisfy its hypothesis.

Let \(d_N\) be shortest lattice distance and \(L_{\rm cov}\) the actual covariant lattice Laplacian in [the plaquette form bound](../../overlap_adjoint_20261205/plaquette_low_mode_count.md), Eq. (3). Write its nonnegative curvature multiplier as \(W_{\rm curv}\), so
\[
L_{\rm cov}\le14D^*D+W_{\rm curv}.
\]
Partition the \(N\)-torus into boxes of side comparable to \(\ell\), \(8\le\ell\le N/8\), with smooth lattice cutoffs \(\chi_B=1\) on the box, supported in a doubled box, \(0\le\chi_B\le1\), and Lipschitz constant \(C/\ell\). Interpret doubled boxes periodically without changing the AP spin convention.

Call a box good if every vector \(v\) supported in the doubled box satisfies the **local** form bound
\[
\langle v,W_{\rm curv}v\rangle
 \le \tfrac12\langle v,L_{\rm cov} v\rangle
        + A\ell^{-2}\|v\|_2^2 ,
\]
for fixed \(A\). A concrete sufficient condition is \(\|1_{\mathrm{supp}\chi_B} W_{\rm curv}\|_{\ell^2}\le\varepsilon\) for a cutoff-independent small \(\varepsilon\): apply Hölder and the four-dimensional covariant Sobolev inequality with \(N^{-2}\|v\|^2\). The latter follows from the ordinary scalar torus inequality applied to \(|v|\); the reverse triangle inequality on unitary links includes the AP seam. Another sufficient condition is simply \(W_{\rm curv}\le A\ell^{-2}\) throughout the doubled box. The form version is the one used below.

## Cutoff estimate on an actual zero mode

Uniform exponential block locality follows from the finite-range norm approximation in [marked locality](../../overlap_adjoint_20261205/marked_locality.md), §2: if the truncation range is less than \(d_N(x,y)\), the relevant block is from the exponentially small tail. Hence both row and column first distance sums of its block norm are uniformly bounded (dimension four, bounded torus shell count). Applying Schur's test to \((\chi_B(y)-\chi_B(x))D(x,y)\) gives \(\|[D,\chi_B]\|_{2\to2}\le C/\ell\), without a gap for \(D\) itself.

For a normalized actual zero mode \(u\), \(D(\chi_Bu)=[D,\chi_B]u\). Apply the global form bound to \(\chi_Bu\), and absorb the half-energy from goodness:
\[
\langle \chi_Bu,L_{\rm cov}\chi_Bu\rangle
 \le 28\|[D,\chi_B]u\|_2^2+2A\ell^{-2}\|\chi_Bu\|_2^2
 \le C_A\ell^{-2}.
\]
Thus \(\|1_B u\|_4^2\le C_A\ell^{-2}\) by the same Sobolev inequality. Summing over the four columns of an actual pure-chiral kernel isometry gives the bound \(\|1_B p_U\|_{\ell^2}\le C_A\ell^{-2}\) for \(p_U(x)=\operatorname{Tr}_{\mathbb C} P_{\ker}(x,x)/4\). No reciprocal kernel mass, synthetic mode, or flat exterior is used.

## One partial mass criterion is enough for shape

Let \(G_U\) be the union of good boxes. For any center \(y\) and \(1\le r\le\ell/4\), its lattice \(r\)-ball meets a bounded number of partition boxes and has at most \(C(r+1)^4\) sites. Hölder therefore gives the fieldwise estimate
\[
\sup_y p_U(G_U\cap B_r(y))\le C_A[(r+1)/\ell]^2 .
\]
For **independent draws on the same field** \(X,Y\) from \(p_U\), this gives
\[
\Pr_U[d_N(X,Y)>r]\ge p_U(G_U)-C_A[(r+1)/\ell]^2 .
\]
No independence of the gauge field from the good-box event or of the two physical bilinears is asserted. Pass from the scalar same-field draw to the actual chiral ordered-pair shape using the [native charged localization comparison](d05_native_charged_shape_localization_0542.md): the actual mean chordal displacement is at least the scalar mean. If with \(\ell\asymp N\) the original normalized charge-four \(p_{\rm red}d\mu_\beta\) law has \(\liminf_N\mathbb E p_U(G_U)\ge\eta>0\), choose \(r=\lfloor c_{A,\eta}\ell\rfloor\) with \(c_{A,\eta}>0\) sufficiently small. The independent law then has positive probability at fixed physical separation, and the actual pair law has a uniform positive mean chordal displacement. Compactness or a fixed finite bump cover gives a separated positive subsequential test. Neither uniform goodness of the entire field nor a full inverse participation ratio bound is required.

This criterion is a bridge from a **physical-scale, source-weighted local form bound** to the D05 shape. The original thermal plaquette first moment is not a proof of the local hypothesis on physical boxes: \(O(\beta^{-1})\) average local squared curvature does not imply a small total \(\ell^2\) norm over \(O(N^4)\) sites. A proof still needs an actual positive charged-mode mass in such boxes (perhaps via a sharper curvature cancellation), the independent charged normalization, and a common continuum limit. No gate or rubric change.
