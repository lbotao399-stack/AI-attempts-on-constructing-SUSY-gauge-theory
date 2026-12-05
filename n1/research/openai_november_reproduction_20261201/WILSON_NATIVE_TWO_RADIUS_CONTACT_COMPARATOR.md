# Native two-radius integrated-current contact comparator

## Upstream distinction carried into the project

The [25 November QCD normalization audit](https://github.com/yang-mills-group/QCD/blob/main/docs/mass-current-normalization.md) separates finite exact contacts, calibrated blocked densities and continuum generator normalization. Its review does not infer the last from separated-point divergence identities or a fitted PCAC mass. The [submission index](https://github.com/yang-mills-group/submissions) labels the later analyses as AI-produced under human supervision with limited human review. The following is an independent finite comparison and target for this project's native Ward hierarchy, not a transfer of QCD conclusions or a reliance on formal acceptance.

## Exact finite comparison

Let \(J_{N,\mu}^{(a)}\) be finitely many actual candidate native current polarizations on **one** admitted trajectory and gauge/Pfaffian law, with complete original Ward-breaking distribution \(R_N^{(a)}\) after the prescribed tuning/subtraction. Fix internal insertions \(O_b\) at \(y\) and external \(F_b\) at physical distance at least \(4r\). Choose a real lattice cutoff \(\chi_{N,r}(x)\) equal to one on the physical \(r\)-ball about \(y\), zero outside the \(2r\)-ball, with lattice derivative on the annulus only, and \(|\nabla \chi|\le C/r\) in physical units. Include the fixed lattice spacing factors according to the underlying current normalization. Define the same-law annular flux and remainder matrices
\[
 L_r^{ab}=-\sum_{x,\mu} (\nabla_\mu\chi_{N,r})(x)\,
 \langle J^{(a)}_{N,\mu}(x)O_b(y)F_b\rangle_N,\qquad
 E_r^{ab}=\sum_x\chi_{N,r}(x)\langle R_N^{(a)}(x)O_b(y)F_b\rangle_N.
\]
Assume the actual finite distributional Ward identity retains all contacts and gives a finite coefficient \(C_N^{ab}\) on the cutoff plateau (a local contact derivative integrates to zero when its whole fixed stencil lies in that plateau). With the sign of \(C_N\) defined by \(\nabla^- J=R+\text{contact}\), exact finite summation by parts gives \(L_r=C_N+E_r\). For two admissible radii or cutoffs,
\[
 L_{r'}-L_r=E_{r'}-E_r=\sum_x(\chi_{N,r'}-\chi_{N,r})(x)
      \langle R_N(x)O_b(y)F_b\rangle_N.
\]
The last test is away from the insertion diagonal; all microscopic contact terms cancel **exactly**. This gives a radius-transport test plus a distinct absolute-current normalization test. If exterior insertions lie outside both supports their variations do not enter. If a contact extends macroscopically under a coarse description, keep its complete fine pullback before using the plateau claim, or include the cut-off tail separately in \(E_r\).

## A supplier with an explicit tolerance

For fixed positive \(r\), the flux pairs only separated points: fixed-volume convergence on that annulus and a controlled integrable envelope suffice to pass that matrix to the continuum. To identify the generator, one still needs **one** anchored flux-versus-contact comparison and its actual absolute cutoff remainder, not just radius stability. For example, if \(J^a\) mix by a real row map \(z\), the reference generator target row \(T_N^b\) is normalized on the same original physical \(O_b,F_b\) pair. With \(M_N=L_{r_*}-E_{r_*}\) and a physically admissible choice of columns with full row rank, the exact matching map is uniquely fixed by \(z M_N=T_N\) whenever the equation is compatible; nearly matching rows satisfy
\[
 \|z-z_0\|\le \| (z-z_0) M_N\|/\sigma_{\min}(M_N).
\]
Approximate measured \(M_N\) can replace it only with an error smaller than that same singular margin and with any overdetermined residual reported separately. The interacting project must produce a uniform margin for this **contact** matrix or the relevant reduced subspace. A nonzero separated two-current denominator is not evidence that \(M_N\) is invertible. If successive radii are used, \(\|L_{r_{j+1}}-L_{r_j}\|\le b_j\) gives a uniform continuum transport only if the actual sum of \(b_j\) stays under the anchor margin; fixed per-step bounds cannot simply be iterated \(O(\log N)\) times.

At each block one can preserve this exact comparator by pushing forward the entire tagged vector: unmarked vacuum, both current/external legs, the annular flux and the plateau remainder coefficient. Form the common signed quotient only after adding child cells. Do not divide by an intermediate signed vacuum, and do not identify a candidate continuum Ward identity solely by rescaling the density to match a fitted mass. The previous physical two-level force contact is part of \(E_r\) if that transport changes the Wilson weight; it cannot be dismissed because the final cutoffs avoid the insertion diagonal.

This is an exact diagnostic and a prioritized X5 supplier, not evidence that the actual continuum annular envelope, plateau remainder and contact rank have been proved for this theory. The mass-tuning and odd separated-current gates remain separate prerequisites.

For an AP-odd current index, take both supports in one seam-free spin chart (or use its exact dual AP test section). A periodic scalar cutoff cannot simply be paired through the stored temporal AP seam. Independent review confirmed this convention, the plateau cancellation and the distinct anchor conditions.