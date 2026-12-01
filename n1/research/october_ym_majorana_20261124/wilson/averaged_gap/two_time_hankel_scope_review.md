# Physical scope of the period-48 two-time Hankel test

Issue 149, B08.3. Independent scope review by OpenAI Codex for Li Botao. Take the original $N=48$ cubic thermal ensemble at the positive endpoint $m=1/2592$, with zero spatial momentum, the original spatially averaged source and summed sink, and the signed-vacuum normalization. The two electric and magnetic source columns and their coherent reflected adjoints are those of the [projected worker][worker]. This review derives the physical inequality independently of any numerical enclosure.

**Fixed-spin inequality.** For external temporal spin $\sigma=\pm1$, the separated matrix $G_\sigma(u)$ on the electric and magnetic source plane is a positive thermal moment. At fixed gap $u$ write $d\nu_{\sigma,u}(x)$ for its positive matrix measure, with $x=e^{-E}>0$ for signed transition energy $E$. From the [physical transfer representation][thermal],
$$
 G_\sigma(u+j)=\int x^j\,d\nu_{\sigma,u}(x),\qquad j=0,1,2,
 \qquad 3\le u,\quad u+2\le 45.
$$
The power $j=1$ uses the positive one-step transfer. Both parities of $u$ are allowed. The antiperiodic fermion seam gives the ordinary thermal trace. Each odd clover–gluino insertion changes Fock parity; the spectral Gram pairs it with its coherent adjoint in the same external spin projection. Both thermal orientations contribute positive weights, including those with $x>1$.

Write $A_j$ for the real symmetric part of $G_\sigma(u+j)$, namely $\operatorname{Re}[G_\sigma(u+j)+G_\sigma(u+j)^T]/2$. For real plane columns $v,w$ at the two consecutive insertion times the exact quadratic form is
$$
 v^TA_0v+2v^TA_1w+w^TA_2w
 =\int (v+xw)^*\,d\nu_{\sigma,u}(x)\,(v+xw)\ge0 .
$$
Thus all principal minors of the four-by-four matrix with block rows $(A_0,A_1)$ and $(A_1,A_2)$ are nonnegative. In particular,
$$
 (v^TA_0v)(w^TA_2w)-(v^TA_1w)^2\ge0.
$$
The two vectors may differ. Taking $w=v$ yields the scalar moment determinant for one fixed reflected plane. For a nonzero scalar measure, that determinant is strictly positive exactly when its positive-weight energies contain more than one value, since it equals its squared mass times the variance of $x$. Strict positivity of a general compression requires linear independence of its two transition columns in this Gram. The trace representation by itself supplies the non-strict inequality. A nonprincipal minor, an electric–magnetic cross reading alone, or a mixture of unrelated spin labels on consecutive lags has no such Gram proof. Real tests of archive entries use both directed off-diagonals in $A_j$ before forming the determinant.

**Seam, plane and source parities.** With source origin $s$ and plane labels $X,Y$ at sink and source, the [fixed-field adjoint identity](adjoint_time_orbit_review.md) is
$$
 G^{(s)}_{\sigma,XY}(k)
 =\overline{G^{(s+k)}_{-\sigma,YX}(48-k)},\qquad 0<k<48 .
$$
The adjoint exchanges the two spatial sums, preserving their combined $48^{-3}$ weight. Both blades commute with $\gamma_5$, which exchanges the temporal projectors. Its change of the coherent external sign cancels the minus sign from the extra traverse of the antiperiodic circle. One interchanges $X,Y$ and complex conjugates when reconstructing an ordered row. With even $48$, an even or odd source subset maps to the subset of parity $s+k$ modulo two; this parity flips at $15$ and $17$ and is preserved at $16$. In the unrestricted translation-invariant law both parity averages equal the full mean. A single fixed field can have different even- and odd-origin means.

For the archive's complete source orbit the triple $15,16,17$ in spin $\sigma$ reflects to $33,32,31$ in spin $-\sigma$. Reversing the temporal block order maps its real symmetric Hankel form to the increasing triple $31,32,33$. The [archive reconstruction](adjoint_time_orbit.md) uses origins $0,\ldots,32$ and their adjoints to recover the whole orbit. The coherent worker retains the electric clover leaves on their adjacent link slices. All six cited separations are disjoint from contact on both thermal arcs.

**Reading a violation.** Average each ordered row in the tested law, form its real Hankel matrix, then take the minor or fixed quadratic form. A strictly negative upper enclosure rules out that law reproducing the projected physical averages at these lags. For a mixture of time orbits the entries are affine in the weights. A common negative quadratic form persists throughout a convex mixture. A determinant test on a continuum of weights must enclose the determinant of the mixed entries throughout that interval. The physical positivity inequality applies after the full thermal integration. It assigns neither a sign to a single field's minor nor a sign to the unrestricted B08 Ward numerator.

[worker]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
