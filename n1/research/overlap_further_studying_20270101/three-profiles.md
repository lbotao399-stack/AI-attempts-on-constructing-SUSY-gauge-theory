# One signed-sector integral with all scalar counterterms eliminated

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the selection, notation and hypotheses of
[the chiral contact theorem](chiral-contacts.md). Independent review pending.

A single profile can be used at every order to suppress the unknown
second and fourth coefficients of the logarithm. Only **one** gauge
copy is needed at each order. This is useful because several
individually large products of integrals occur in the connected
formulas of that theorem.

## 1. The measurement

Choose a real smooth test $f$ of compact support in a fixed ball
with integral $F\ne0$. Take three disjoint translates $f_j$, using
translations by whole lattice steps on every retained fine lattice.
For example take centers $b e_j$ for $j=1,2,3$ with $b$ a sufficiently
large integral multiple of the fixed original spacing $a_0^1$.
Skip periods too small to contain this chart. Define
\[
     \alpha=(1,e^{i\pi/3},e^{-i\pi/3}),\qquad
      H=\tfrac12\sum_{j=1}^3\alpha_j f_j .
\]
Thus $\int H=F$. The gauge weight stays real and unchanged.
$H$ is only a polynomial test of the mass insertions. One can
evaluate it by polarization on real profiles.

Let $A_k(H)$ be (3) of the chiral contact theorem on the original
regulator, without any scalar subtraction. For every fixed $k\ge1$,
\[
 \boxed{\quad \lim_{d\to\infty}\lim_{N\to\infty} A_k(H)
                    = \frac{\xi^k F^{2k}}{(2k)!} .\quad}             \tag{1}
\]
This is an integral over $\nu=4k$ with its actual Pfaffian
saturation, including coincidences *within* each of the three
balls. The opposite chirality uses $\nu=-4k$. In particular, if
$\xi\ne0$,
\[
 \lim \frac{A_k(H)}{A_1(H)^k}=\frac{2^k}{(2k)!},
   \qquad \lim\frac{2 A_2(H)}{A_1(H)^2}=\frac13 .                    \tag{2}
\]
The common mass normalization cancels in (2).

## 2. Proof with no translation assumption on the counterterm grid

Use the finite logarithm in the sense of formal series about the
original vacuum. Put $w_j=\alpha_j/2$ and $p_m=\sum_j w_j^m$.
Then $p_1=1$ and $p_2=p_4=0$. For each finite regulator set
\[
 \mathcal D(t)=\log B_H(t)-\sum_j\log B_{f_j}(w_jt).
\]
Every scalar subtraction in the logarithm of the common schedule
is local in the original profile arguments, by [Products §4](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
No mixed term can occur between disjoint closed supports, even
when derivatives are used. The higher bare arrays are zero on this
list by weight, as in §3 of the chiral contact theorem. Hence the
same difference calculated with **completed** series is exactly
$\mathcal D$ at every regulator. No equality of the numerical
counterterms at the three placements is needed.

The unsubtracted $B_{f_j}$ are identical by the exact translation
of the fine torus. The spin signs square to one on each mass mark
and translation preserves the index. It follows that
\[
      [t^{2k}]\mathcal D=L_k(H)-p_{2k}L_k(f).
\]
In the ordered limits the left side tends to
$(1-p_{2k})[t^{2k}]\log\cosh t\cdot\xi^k F^{2k}$ by the completed
formula. The local changes to the number-free product in (2)
of the chiral theorem again cancel by disjointness. For $k=1,2$
the second term on the right is exactly zero at cutoff. For $k\ge3$
use (4) of that theorem for $L_k(f)$. This proves convergence of
each logarithm coefficient to the required value. Odd coefficients
vanish by the centered axial selection. Exponentiating at any
fixed order proves (1). In particular a product of two divergent
counterterms cannot survive through exponentiation.

Two translates would not suffice for both cancellations with the
same nonzero response. Indeed $w_1^2+w_2^2=0$ implies
$w_1^4+w_2^4=2w_1^4$. This minimality concerns identical translated
profiles weighted by constants.

## 3. Cancellation already on one finite lattice

There is a shorter direct check for the actual final scheme in
[Translations (5)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
Write $C$ for the scalar exponent removed there and $P_N C$ for
its lattice translation average. The common-schedule completion
of the finite mass polynomial is $e^{-P_N C} B$ in these units.
For the single chiral direction the only degrees in $C$ are
two and four, by the weight argument and
[Axial, Lemma 1](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md)
with its corrected charge proof. Each averaged degree $m$ is
local and invariant under the chosen translations. Hence
\[
                (P_N C)_m(H)=p_m(P_N C)_m(f)=0 .
\]
Thus the bare polynomial and this completion agree at every fixed
order on all sufficiently late lattices. The same power sums
annihilate the finite local change to the number-free product in
the limit. This argument averages the **logarithm** as prescribed.
Averaging the exponential of a noninvariant counterterm would
not justify the cancellation.

## 4. Real readings and a positive first coefficient

For a radial $f\ge0$ and the three coordinate centers, take the
test at face value in the positive ordered measure of
[the sector identity](sectors.md). At each order it is a real
number even before taking limits. Indeed a proper signed permutation
swaps the last two axes and changes the sign of axis four, mapping
the profile to its conjugate. The polarized measure is real and
invariant. The coefficients of order higher than two need not be
positive on individual gauge fields.

Let $G(f_i,f_j)=z^2\omega_1(\mathsf M_+(f_i)\mathsf M_+(f_j))$
in the ordered units. All diagonal readings are equal by translation
and all off-diagonal ones equal by proper signed permutations.
Since $p_2=0$ and $p_1^2-p_2=1$, exactly
\[
                      A_1(H)=\tfrac12 G(f_1,f_2).                   \tag{3}
\]
Thus no local contact survives in the denominator. It is
nonnegative by the mixed determinant of the positive mass marks.
By the additive comparison with the chirality-reflected ordered
contact in [the contact limit](contact-limit.md) the same limiting
denominator can be read from a double Ward incidence with a
separated mass spectator, under its hypotheses. This does not
supply the strict limiting lower bound.

A test to any finite order requires only the three balls and the
same complex weights at every step. It gives a signed-sector
observable different from the homogeneous $R_k$. In particular,
the cancellations in §2 use the spatial phases of $H$. There is
no inference for a source equal to one on a growing torus, and
(1) by itself is not an assertion about a probability law at
nonzero mass.
