# Native finite PV tilt controls all but one Kramers doublet

Keep the exact original anchored probability at \(\epsilon>0\):
\[
 d\mathbb P_\epsilon(U)=Z_\epsilon^{-1}\,a_\epsilon(U)\,p_\epsilon(U)\,dU,\quad
 M_\epsilon=D+W+\epsilon I,\quad
 B=M_\epsilon^\dagger M_\epsilon,\quad p_\epsilon=\det B^{1/4}.
\]
Here \(a_\epsilon\ge0\) contains the actual Wilson/collar restriction, orientation fixed on the applicable positive branch, exact source anchors and any original reference density multipliers. No statement is made on a channel without this positive density or on literal Ward insertions removed by hand. Assume the true singular spectrum of the shifted operator has the physical Kramers even multiplicity (for instance \(H=\gamma_5M_\epsilon\) Hermitian with its actual commuting Kramers symmetry). This symmetry must be checked for the chosen contact. View every multiplicity as a collection of two-slot doublets and order \(\sigma_1\le\sigma_2\le\cdots\). Let \(g(\lambda)=\lambda^{-1}(x/(\lambda+x))^k,\;x=r^2\), set \(a_i=g(\sigma_i^2)\) in descending order and use the one exact positive same-normalizer tilt
\[
 \mathcal U_t=\det(1+t g(B))^{1/4}=\prod_i\sqrt{1+t a_i},\qquad t>0 .
\]

**No multieigenvalue pairing is needed for the tail.** Group consecutive doublets \((1,2),(3,4),\ldots\). A pair factor is at least \(1+t a_{2j}\); an unmatched last factor is at least one. Since \(a_{2j+1}\le a_{2j}\), the entire sum after \(a_1\) is at most \(2\sum_j a_{2j}\). Multiplying the inequalities gives the pointwise bound
\[
 \operatorname{Tr}g(B)-2g(\sigma_1^2)\le4(\mathcal U_t-1)/t .
\]
It remains true under the original normalized average, without conditioning or a comparable pair hypothesis. One doublet cannot be removed from this exception using this argument or a universal bound of the same type: with only one divergent \(a_1\) and all other fixed \(a_i\), \(\mathcal U_t=O_t(\sqrt{a_1})\), not \(O(a_1)\). Multiplicity of the smallest value causes no ambiguity: remove just a single doublet; all its equal partners are included in the controlled tail.

**One exact deflated pressure remains.** The literal Pf factor is \(\prod_i\sigma_i\). Write \(p_{\rm del}=\prod_{i\ge2}\sigma_i\). For \(\sigma_1\le r\), the still-uncontrolled expectation of the first doublet, normalized by \(2Z_\epsilon\), is within factors \(2^{-k}\) and \(1\) of
\[
 Z_\epsilon^{-1}\int_{\sigma_1\le r}a_\epsilon p_{\rm del}\,\frac{dU}{\sigma_1}.
\]
For \(\sigma_1>r\), its exact trace is part of the previous intermediate/high leakage estimate; do not bound it by \(r^{-2}\) on every history. With \(F_\epsilon(u)=Z_\epsilon^{-1}\int_{\sigma_1\le u}a_\epsilon p_{\rm del}\,dU\), layer cake gives
\[
 Z_\epsilon^{-1}\int_{\sigma_1\le r}a_\epsilon p_{\rm del}\,\frac{dU}{\sigma_1}
 =F_\epsilon(r)/r+\int_0^r F_\epsilon(u)u^{-2}\,du .
\]
There is no change of denominator, no discarded Pf sign, and no surrogate source. A sufficient uniform cofinal target for an \(O(s^2)\) volume-normalized pressure is \(F_\epsilon(u)\le C V s^2 r (u/r)^{1+\nu}\) on \(0<u\le r\), \(\nu>0\). Linear decay alone leaves the logarithmic integral unsubdued. This is presently an unproved native, one-doublet deleted sublevel target; it is not conditional volume of a toy chart.

**An alternate true shifted pairing supplier, whenever its localized input is verified.** Let \(G=(D+\epsilon I)^{-1}\), \(W\succeq0\), \(K=\|W^{1/2}G\|\), \(C_*=1+\|W^{1/2}\|K\). Re\(G\succeq0\) by accretivity, so \(I+W^{1/2}GW^{1/2}\) has inverse norm at most one. Exact Woodbury multiplication gives
\[
 \|I+WG\|\le C_*,\qquad
 (I+WG)^{-1}=I-W^{1/2}(I+W^{1/2}GW^{1/2})^{-1}W^{1/2}G,\quad
 \|(I+WG)^{-1}\|\le C_* .
\]
As \(M_\epsilon=(I+WG)(D+\epsilon)\), all ordered singular values compare in both directions within \(C_*\). This is a pointwise comparison on the same field, not a perturbative bound on \(W/\epsilon\). No \(\gamma_5\)-Hermiticity required for this estimate itself.

For the bare overlap \(D\), \(\Re D=D^\dagger D\), \(\gamma_5D\gamma_5=D^\dagger\), and \(D\) is normal. In every eigenspace \(D^\dagger D=\lambda I\), \(0<\lambda<1\), write \(D=\lambda I+A\). The invertible \(A\) anticommutes with \(\gamma_5\), so the two chiral subspaces have equal dimension. \(H_\epsilon^0=\gamma_5(D+\epsilon)\) then has zero trace on that space and square \(((1+2\epsilon)\lambda+\epsilon^2)I\), hence opposite signs pair exactly. With the bare Kramers symmetry they pair into pairs of doublets. A bare zero block must independently have even doublet count (or be absent); the \(D=1\) modes are hard and cannot enter the compared window if \(C_* r\ll1\). If actual \(M_\epsilon\) has Kramers doublets and \(C_*\) is bounded, group ordered shifted doublets by these same bare pairs. Each group has ratio of squared singulars at most \(C_*^4\). Thus the **whole** desired filtered trace on those paired slots can be bounded by the comparable-pair inequality from the previous packet. If only some fields certify pairing, bound the remaining first doublets by the above actual one-deleted pressure, not by renormalizing the good fields.

Examples of legitimate sufficient inputs for \(C_*\): a nonzero bare gap \(c/b\) and actual contact norm \(O(1/b)\); or a bounded norm contact exactly supported on a sparse line in the real nonresonant free-AP identity-exterior chart with small admitted angle fills. In the second case the massive free AP inverse has \((G^\dagger G)\) and \((GG^\dagger)\) kernels bounded by \(C(1+d)^{-2}\) uniformly in \(\epsilon>0\) (dyadic free symbol on the shifted AP grid; its deepest shell has \(O(b^{-2})\)); Schur testing with exponential transverse pin envelope on one line gives bounded \(\|JG\|,\|GJ\|\). The exact sign-contour perturbation \(D(U)-D_0=J L J\) with \(\|L\|\ll1\) and ordinary localized Woodbury transfer these two bounds to the true chart; for contact supported where \(J\) is bounded below, \(\|W^{1/2}G\|\le C\|JG\|\). This example has actual sparse, possibly nonchiral contact and genuine link perturbations, but is not a cofinal abundance estimate. No bare gap or uniform weighted pin bound is presumed on resonant or topologically nontrivial fields. The original finite tilted partition bound is a separate physical target. Neither the deep pressure nor the physical Ward gate is thereby closed.

Exact finite replay: 34,208 rational checks for the all-but-one doublet bound, the Woodbury factor and its two norm bounds, and the one-deleted spectral layer identity. This does not sample the original physical measure.


### Exact exception-rank variant for resonant bare histories

Instead of requiring \(G\) bounded at every bare mode, let \(P\) be *any* spectral projection commuting with normal \(D\) and \(G\), and put \(G_>=G(1-P)\). Its real part remains nonnegative. The same bounds hold for \(\Phi=I+WG_>\) with \(C_*=1+\|W^{1/2}\|\|W^{1/2}G_>\|\). The literal identity
\[
 M_\epsilon=\Phi(D+\epsilon)+WP
\]
has discrepancy rank \(r_0=\operatorname{rank}(WP)\), not necessarily rank \(P\). By singular-value rank interlacing and the two-sided bound for \(\Phi\), for counts of singular values \(\le u\),
\[
 n_{D+\epsilon}(u/C_*)-r_0\ \le\ n_{M_\epsilon}(u)
 \ \le\ n_{D+\epsilon}(C_*u)+r_0.
\]
For example the upper estimate follows by intersecting the actual \(\le u\) right-singular space with \(\ker(WP)\), which removes at most \(r_0\) dimensions, then \(\|(D+\epsilon)v\|\le C_*u\|v\|\) on the intersection; the reverse swaps the two operators. On a flat AP resonant exterior isolate the bounded-dimensional first momentum shell in \(P\); the same weighted free estimate holds on its complement and removes the divergent \(1/\epsilon\) factor from the comparison. This is a count comparison, not a comparable pairing for every shifted indexed doublet, and an \(O(1)\) count floor cannot be integrated to zero; for the remaining extreme singularity retain the actual one-deleted criterion above. The exact rank identity itself requires no physical comparison of laws or conditional-weight redefinition.
The exception-rank multiplication and rank bound add 8,568 exact replays, for 42,776 total.
