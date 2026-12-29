# Two opposite rows with no rank bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09. 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6, author.
[Fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e4be4b0094ee780f6b407aabf49357b27bb8d321).

## 1. Which part has to be estimated

Use [Probe §1](separated_probe.md), including its hypotheses, common
history bracket and all choices of scale. The sequence $C_*$ of
[Frames §1](frames.md) may absorb fixed powers of $Y$ with
$\log Y=o(u)$. Thus $C_* L^{-u/8}$ is rapid. Fix $b>0$ with
$q/b\le P_N$ and $b/q\le P_N$. This includes the physical window
$b=C a$. At a draw let $f$ be a plus coordinate of $F=B-T$ and
$w$ a minus coordinate of $B,F$ or $T$. Use the reflected statements
for the opposite order. Put
$$
 Z_{cd}=\mathcal W_s(fE_c,wE_d),\qquad
 \Lambda=\|\mathcal W_s(\varnothing)\|=P_s(\varnothing).
$$
We want a rapid bracket of $\sum_{c,d}\|Z_{cd}\|$ on a specified
event. This keeps the full coefficient ket with both complete
height ties in their ordered slots. In this note all rows are
centered.

By [Mixed (1),(7)](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
the part with $\max(c,d)\ge b$ is rapid. Summing the remaining
matrix along either axis gives marginals whose sums of norms have
rapid brackets, by subtracting the high part from the corresponding
star. This includes the kernel on each side. These statements hold
under arbitrary further restrictions of a positive bracket. Thus
one may delete any one row and any one column of the low rectangle
and estimate what remains. Indeed reconstruct each deleted entry
using its row or column sum and the other entries, first for one
axis, then for the other. This costs at most a factor four plus
fixed multiples of the marginal variations. There is no pointwise
division by a marginal.

We give two sufficient conditions below. The first uses one
separated measurement with the floor of Frames. The second has
no bound on the number of low modes and needs no spectral
isolation or physical test frames.

## 2. Size of the discrepancy in the true retained norm

Write $P_< =\sum_{0\le c<b} E_c$. Then
$$
          [\Lambda\,\|f P_<\|^2/q]\le P_N L^{-u/4}.                \tag{1}
$$
For the proof work on the full-column stratum of $B\Pi$. The
remaining integrand is zero. Use the exact compression of
[Lines (2)–(3)](../mass_gap_d01_sharp_lines_20261229/sharp_lines.md)
with $B=(H;h)$, $f=g+\tau H$, $g\Pi=0$, $h\Pi=0$,
$A=h_+Xh_-^T$, $D_\pm$ the two regularized inverse square roots,
$U=X h_-^T D_-$, $V=D_+ h_+ X$, $R=X-UA^\dagger V$, $z=gU$.
The quantities $X,R$ act only on the positive complement. Here
$h$ denotes an output block. The bound needed is
$$
 [\Lambda(\|\tau\|^2+\|z\|^2+q\|gR\|^2)]\le P_N L^{-u/4}.
$$
Indeed the first two summands inside the bracket are paid by
$P_s(f)$ with the indicated $\Lambda$. For the last apply the
[screened estimate (3)–(5)](../mass_gap_d01_full_ket_screened_weighted_reconstruction_20261229/D01-original-screened-mixed-inverse-source-rapid-defect-with-full-retained-ket-weight-dec29.md),
which costs $4q$ times the microscopic opposite complete-pair sum
with $f$ held, up to the fixed partner count. Both rates are those
of Probe (1) for zero or one ordinary mark at constant profile.

On the positive part $P$ of $P_<$ the right inverse of $X$ on its
image costs at most $2b$ in operator norm, eventually. Right multiply
$$
                 gX=gR+z A^\dagger D_+h_+X
$$
by this partial inverse giving the projector $P$ on the left.
The norm of $A^\dagger D_+$ is at most one. Consequently
$$
 \|fP_<\|\le 2b\|gR\|+\|z\|\,\|h_+\|+\|\tau\|\,\|H\|.
$$
The last term includes the entire zero part. Use
$\|h_+\|+\|H\|\le\sqrt q P_N$ from Defect and the upper bound
on $b/q$. This proves (1). No upper estimate on the largest
positive inverse was made.

For arbitrary plus and minus coordinate rows $e_i,e_j$ we use
$$
              \|\mathcal W_s(e_i,e_j)\|^2
                       \le 4\Lambda P_s(e_i,e_j).                 \tag{2}
$$
On full column rank this follows from
[Opposite (3)–(4)](../mass_gap_d01_opposite_source_supermultiplicativity_20261229/D01-original-opposite-line-positive-source-supermultiplicativity-via-output-Gaussian-dec29.md)
and Retained (1). The two opposite one-excitations are orthogonal
by charge. Their wedge alone gives squared norm
$P_s(e_i)P_s(e_j)$ for each of the four partner choices.
The sum of the four full squared norms equals
$2\Lambda P_s(e_i,e_j)+2P_s(e_i)P_s(e_j)$, which proves (2).
On deficient rank some chirality lacks **at least two** complex
kernel coordinates, since the column map is paired. Only one
external coordinate of that chirality occurs, so every such
coefficient vanishes. This last argument is specific to opposite
chiralities.

## 3. One separated family suffices for the full ket

Take the gauge event in Frames §1 with **one** family replacing
three. The hypothesis can more generally be just
$[\mathbf1_{\mathcal E} M]\le C_*$ with (2) there and the same
finite rank and high floor bounds. In the one-family case this
follows from Frames (3)–(4) and the unmeasured Probe. For example
it applies to the original physical
[two-line](../mass_gap_d01_screened_source_range_tail_20261229/D01-rank-two-disparate-heights-sharp-tail-without-comparability-600-dec29.md)
and [kernel plus one](../mass_gap_d01_screened_source_range_tail_20261229/D01-kernel-four-positive-single-line-separated-source-trace-600-dec29.md)
measurements with the additional physical-polynomial rest floor
specified in the [future-ket bound](../mass_gap_d01_screened_source_range_tail_20261229/d01-actual-future-ket-weighted-aux-noise-on-separated-low-class-dec29.md).


Use the variation over all heights in the group and zero.
Take paired orthonormal bases there, one for each sign. For
every pair of basis coordinates (2) and Frames §4 give
$$
 q\|\mathcal W_s(e_i,e_j)\|\le C_*\sqrt{\Lambda M}.
$$
In fact $q^2 P_s(e_i,e_j)$ is a sum of a fixed number of
complete words with two additional $\sqrt q$ lines. The
saturated upper bound $C_*M$ there applies regardless of
visibility of these extra lines to $B$. In the low group use
the first estimate (1) with threshold $2Ca$ or larger fixed
physical multiple to cover the group. Thus the variation in
that finite rectangle costs at most
$C_*\sqrt{\Lambda M}\|fP_<\|/\sqrt q$ using $\|w\|\le\sqrt q P_N$,
and has rapid bracket by Cauchy–Schwarz.

For the remainder it suffices to apply Mixed (1) at $b=q$.
On the remaining pairs the maximum height is at least $t$,
so we incur $\max(1,q/t)$. For a polynomial floor this is
immediate. For a $C_*$ floor retain the rate in that argument.
All occurrences of a rapid input in Lines §§2–5 and Mixed §2
there are the bounds on $P_s(f)$ and $q\sum_e P_s(f,e)$ or
consequences by finitely many Cauchy inequalities, using only
polynomial costs (in (6) of Mixed use the uncut-$f$ proof
given there). Thus the high estimate at $q$ costs
$P_N L^{-\delta u}$ with some fixed $\delta>0$. Multiplication
by $C_*$ preserves rapid decay. This proves the full unweighted
opposite estimate with no restriction on the occupied output
rank or degree. A single *uncut* positive source moment and
the microscopic one-error estimates suffice here.

## 4. A rank-independent spatial criterion

Now make **no** rank or spacing hypothesis. Use $b$ of §1
and write $a_c=fE_c/\sqrt q$, $v_d=wE_d/\sqrt q$ for
$0\le c,d<b$. Put $A=\sum a_c$, $V=\sum v_d$.
Let $\alpha_c,\gamma_d$ be chosen at the draw with
$\sum|\alpha_c|+\sum|\gamma_d|\le P_N$. Form the two row
subspaces
$$
       S=\operatorname{span}\{a_c-\alpha_c A\},\qquad
       T_0=\operatorname{span}\{v_d-\gamma_d V\}.
$$
The choices may all be zero. Taking coefficient one at one
specified height and zero elsewhere implements the deletion
in §1, since the adjusted row at that height is then the
negative sum of the others. Thus one can work with just the
cyclic spans of the surviving projections of these **two**
rows. Let $d(i,j)$ be the physical torus distance of their
sites for microscopic coordinates $i,j$.

Here is a sufficient condition at the draw, uniform on an event
$\mathcal A$. For all $K\in S\otimes T_0$ with the complex
Hilbert tensor norm, suppose
$$
  \sum_{i,j}\frac{|K_{ij}|^2}{(a+d(i,j))^2}
                     \le C_*\,\|K\|^2 .                            \tag{3}
$$
Then
$$
      [\mathbf1_{\mathcal A}\sum_{c,d}\|Z_{cd}\|]\le\epsilon_N .   \tag{4}
$$
In particular the criterion contains no determinant or inverse
of $D$ and allows an unbounded number of heights. An empty span
makes it automatic.

For the proof let $\mathcal W_s$ act bilinearly on this matrix
of microscopic rows. Replacing $a_c,v_d$ by their adjusted
forms in $q\mathcal W_s(a_c,v_d)$ changes the sum in norm by
at most a polynomial times the two marginal variations of §1
and the norm of the total low sum. This follows by expanding
the two subtractions and summing $|\alpha_c|,|\gamma_d|$.
For one fixed output coefficient take phases $\theta_{cd}$
of modulus at most one attaining the absolute sum on these
adjusted words. Put
$$
        K=\sum_{c,d}\theta_{cd}
           (a_c-\alpha_c A)\otimes(v_d-\gamma_d V).
$$
In the original family $a_c\otimes v_d$ every coefficient
after expansion is bounded by
$(1+\sum|\alpha_c|)(1+\sum|\gamma_d|)$. These tensors are
orthogonal in both height indices, so
$\|K\|\le P_N\|A\|\|V\|$. No rank factor occurs.

By (2), weighted Cauchy–Schwarz and (3), the absolute sum for
this coefficient is at most
$$
  2\sqrt{\Lambda}
  \left(\sum_{ij}\frac{|K_{ij}|^2}{(a+d(i,j))^2}\right)^{1/2}
  \left(q^2\sum_{ij}(a+d(i,j))^2P_s(e_i,e_j)\right)^{1/2}.
$$
Both choices of a partner give the same complete-pair weight.
The expression under the last square root
has polynomial bracket by [Probe (5)](separated_probe.md)
at the endpoint $p=2$. Since $\|V\|\le P_N$, (1) pays the
remaining square by $C_*L^{-u/4}$. Apply bracket Cauchy–Schwarz
and sum the fixed number of output coefficients. This proves
(4). Arbitrary further joint tests of modulus at most one are
therefore also paid.

In fact let $\mathcal C$ denote the optimal constant on the
right of (3), taken as zero on an empty space. The proof gives
on the entire gauge law
$$
 \left[\frac{\sum_{c,d}\|Z_{cd}\|}{\sqrt{1+\mathcal C}}\right]
                    \le \epsilon_N .                              \tag{5}
$$
This is a localization of an upper estimate, with the original
divisor and without any alteration of the target norm. All
choices used in estimates of events or weights are understood
measurably. The finite Gram matrices, ranks and spectral
projections allow such choices.

## 5. When one sign at a time is enough

Condition (3) is equivalent up to a polynomial factor to the
following small-distance estimate. For dyadic $a\le t\le1$
and all $K\in S\otimes T_0$,
$$
       \|\mathbf1_{\{d(i,j)\le t\}}K\|^2
                             \le C_* t^2\|K\|^2.                   \tag{6}
$$
Include $t=a$ and $t=1$ in the list. The forward implication
costs at most four. For the converse sum over the dyadic shells,
using $O(N)$ scales, the innermost ball and the trivial bound
on the remaining torus.

Here is one way to check (6). Tile at scale $t$ with disjoint
cubes $Q$ of side comparable to $t$. Enlarge each to $Q^+$ by
distance $t$. Suppose for each cube at least one holds:
$$
   \|\mathbf1_Q|_S\|_{\rm op}^2\le C_* t^2,\qquad
   \|\mathbf1_{Q^+}|_{T_0}\|_{\rm op}^2\le C_* t^2 .               \tag{7}
$$
The sign can depend on the cube and scale. On cubes using the
first inequality the norm squared in $Q\times Q^+$ is bounded
by $C_*t^2\|(1\otimes\mathbf1_{Q^+})K\|^2$, by applying the
restriction to the first tensor factor. The enlarged cubes have
bounded overlap. On the others use
$C_*t^2\|(\mathbf1_Q\otimes1)K\|^2$ and disjointness.
This proves (6), including when there are peaks of opposite
signs in different parts of the torus. Conversely (6) applied
to a simple tensor bounds the **product** of the two squared
restriction norms to a common ball of diameter at most $t$
by $C_*t^2$. This latter bound alone is not used as a sufficient
condition for general entangled tensors.

For example a uniform counting-to-physical $L^4$ bound
$a^{-1}(\sum_i|v_i|^4)^{1/4}\le C_*\|v\|_2$ on just one of
the subspaces gives (7) by Cauchy–Schwarz on $O((t/a)^4)$
coordinates. One can use a larger subspace containing the
adjusted rows when checking (3), (6) or (7). None of these
assertions substitutes a condition on a single unprojected
row for a condition on its projected span.

For a telescoped $B,B$ versus $T,T$ comparison use the
criterion for each of the two opposite discrepancies. This
gives unrestricted rank **on the specified event**. The new
residual is spatial concentration with both signs near the
same positions after the marginal reductions. Bounding that
part on the original law, and bounding the surviving $T,T$
in the required low-tail limit, remain separate problems.

Signed by OpenAI Codex GPT-6 under Li Botao.
