# The physical translation obstruction is nonzero

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work on the massless AP selection with
the hypotheses of [Physical §§1–5](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
and [Three readings §1](three-readings.md). Use the existing
finite list and restriction results of [Localization §§1,4,6](../overlap_quantum_supercharge_rigidity_20261229/localization.md)
through $N=12$ and the supplied two-coordinate annihilator in
[Detector (1)](detector.md). We use no hypothesis identifying a
physical product with a formal one.

**Result.** On the physical associated graded the linear map
\[
  [Y]\longmapsto [p_1y_2-p_2y_1],\qquad q_{\rm gr}y_i=p_iY,
       \qquad (10,5)\longrightarrow(12,4)                          \tag{1}
\]
is an isomorphism. Here $q_{\rm gr}$ is the diagonal physical
charge and the pair of labels means $(N,r)$. With the additional
hypotheses of [Translation square](translation-square.md) and
$\xi\ne0$, in its secondary normalization this gives
\[
                         \boxed{\ \Delta=l u-k p\ne0 .\ }           \tag{2}
\]
In particular the alternative that both products $SC_4$ and $X^2$
vanish on the physical graded cohomology is excluded. The zero
obstruction sufficient test there cannot settle the other alternatives.

## 1. Why one inverse of the physical charge is controlled

The issue is the intermediate inverse in (1). An arbitrary
isomorphism of unmarked complexes, without control of the
translations, would not prove the result.

Use the three **top** cuts $N=10,11,12$ and all required neighboring
charge blocks. Take the normalized matrices of First in the physical
quotient at interior level $j$, with $M=a_0/a_j$ in reference
units. Set
\[
     d_j=\gamma_j I_j^{-1}q_{\rm gr}I_j,\quad
     P_{i,j}=M^{-1} I_j^{-1}p_i I_j,\quad
     \partial_j=d_j/\alpha_j,\qquad |\gamma_j|=M^{-1/2}.
\]
Here and below changes of coordinates between different cuts
use the corresponding map on each side. The supplied $\alpha_j$
is the physical $J_i$ column of [Incoming §1](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md),
with the same phase as $d_j$. In particular
$0<|\alpha_j|=o(|s_j|)$ with $s_j$ the first cancellation scale.
The $P_{i,j}$ are bounded, commute with $\partial_j$ and converge
to the free translations. The last assertion uses the two
normalized supercharges and the translation identity of
[Symmetry (5)–(6), Theorem 3](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
The rescalings do not change rank. Explicitly (1) in these
normalized variables is the transport of the original map times
$\alpha_j/(\gamma_j M^2)$.

Use the splittings in Three readings (1)–(3), with the free
pairs included. They give bounded chain sections $e_j$,
projections $\pi_j$ and homotopies $h_j$ on the top cuts with
\[
      \partial_j h_j+h_j\partial_j=1-e_j\pi_j,\qquad
             \pi_j e_j=1,\qquad \pi_j\partial_j=0 .                 \tag{3}
\]
The maps all have limits. On the limiting free and tree pairs
$h_\infty$ is zero. On the remaining list pairs in tree
cohomology it is the partial inverse of the given list action
$D_{\rm list}$, sending its image to the chosen preimage.

For detail, in the moving coordinates take as contractible pairs
the sources and their actual $\partial_j$ images. To form a
converging basis use images divided by the following gains:
$1/\alpha_j$ for the free pairs, $s_j/\alpha_j$ for the tree
pairs, and one for the list pairs. Independence in the limit
is the free cancellation followed by (2) of Three readings.
Use the exact final section for the remaining columns. It
is closed on the associated graded since the only surviving
arrows there have strictly lower output in the full complex.
Map each divided image back to its source divided by the same
gain and kill the other columns. This gives (3) and the
asserted limits. All changes including the sections can be
made rotation equivariant for the opposite spin.

Here is a useful consequence. Start with a limiting free
representative of a tree cycle, apply a translation and then
$h_\infty$. If the translation is a list boundary in tree
cohomology, the result represents a primitive there. The
translation preserves the free jet representatives in the two
holomorphic directions, and commutes with the tree action on
invariants. In the basis just constructed all tree image
components of the translated cycle are killed and the list
image components go back to their sources. In choosing this
basis it is important that the limiting list targets are the
actual $ED_{\rm list}F$, possibly including tree boundaries.
Their classes give the asserted computation in the quotient.
The limiting projection of a tree cycle whose class is list
closed reads its list cohomology class, by the same basis
decomposition.

## 2. Evaluating the limiting physical matrix

The intermediate weight of $p_iY$ is three and its $N$ is
eleven. There are no survivors at $N=11$ in either the target
or primitive spaces. Thus (1) is defined and independent of the
choices, also when replacing $Y$ by $Y+q_{\rm gr}B$, since
the translations commute. In the moving coordinates its exact
matrix is
\[
    \pi_j (P_{1,j} h_j P_{2,j}-P_{2,j} h_j P_{1,j}) e_j .           \tag{4}
\]
Apply (3) to see that the expression before $\pi_j$ is closed.
The limit of (4) is obtained by the same formula on list
cohomology with the translations and the partial inverse
described above. There is **no** passage to the limit of
$\partial_j$ on uncontrolled vectors.

Use the existing common-axis coordinates of Localization.
There the source line is represented, up to a nonzero scalar,
by
\[
                 Y_*=\beta\gamma_{01}\gamma_{02}
                                 \gamma_{10}\gamma_{11}\gamma_{20}.
\]
Indeed the $b=1$ line has minimum derivative cost eight for
five distinct positive jets. This is the only possible monomial
on the axis. The existing [partner normalization](partner.md)
also detects it. Use the contractions $\iota_f$ of Localization
Proposition E normalized by $\{D_{\rm list},\iota_f\}=L_f$
in SU(2). They preserve the lists. Only linear and constant
Hamiltonians are needed. For the linear coordinates $z_i$,
$L_{z_1}=p_2$, $L_{z_2}=-p_1$. Thus in the limiting matrix
we can take $y_1=-\iota_{z_2}Y_*$ and
$y_2=\iota_{z_1}Y_*$. On jets with the point of evaluation fixed,
$[p_i,\iota_f]=-\iota_{\partial_i f}$. Indeed $p_i$ shifts
the jet label after evaluation and does not differentiate a
number. Consequently
\[
 \begin{aligned}
 p_1y_2-p_2y_1
 &=p_1\iota_{z_1}Y_*+p_2\iota_{z_2}Y_*\\
 &=D_{\rm list}(\iota_{z_1}\iota_{z_2}Y_*)-\iota_1Y_* .             \tag{5}
 \end{aligned}
\]
Here $\iota_1$ means the constant polynomial one. The formula
holds in tree cohomology by the supplied restriction result.
All primitives are inside the finite list cut. The weight
of the scalar in (5) is four.

To check nonvanishing use the $b=2$ row $f_2$ already given
in [the certificate](detector.json). It kills list boundaries:
on a tree cycle (1) of Detector gives $f_2 Q_1=-f_3 Q_0=0$
on the $b=3$ input, and [Physical, Lemma 6](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
identifies the induced list action up to a common nonzero
factor. It kills tree boundaries by restriction. Only scalars
are tested, as required. In the trace-dual Cartan ordering the
first coordinate needs a third jet, which is absent. The second
is
\[
           \beta\beta_{01}\gamma_{02}\gamma_{10}
                              \gamma_{11}\gamma_{20}.
\]
It occurs exactly once in $\iota_1Y_*$, by replacing the first
odd factor, with no sign. Its coefficient in the row is
$-1/16$. Changing the units of the axis or the derivative
factorials only multiplies this single surviving reading by a
nonzero scalar. In particular no relative conversion between
the two row entries is needed to test zero. This proves the
nonzero limit of (4). Since (4) represents a nonzero rescaling
and invertible changes of coordinates of one fixed physical
map, (1) follows.

## 3. Consequence for a putative survivor

The correction $\xi b^X$ in Translation square (4) vanishes
on passing to the top. The calibrated secondary $Y$ has
nonzero top class for $\xi\ne0$. Thus (1) proves (2).
If the weight-four lines survived, necessarily
\[
                   p=0,\qquad l u=\Delta\ne0 .
\]
This is an equality of **calibrated** measurements. No
normalization of the physical secondary source by its
limiting coefficient on the axis has been assumed.

[Checks](test_np_obstruction.py) read the saved two-coordinate
test, check the translation sign on jets and exercise the
three-scale inverse on moving exact pairs.
