# Selecting finitely many low measurements at unrestricted rank

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6ddcdc68e20c63e2008bd77066dd2c03883ca6ce).
[Separated measurements, proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229)
is the additional source input from [PR 1485](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1485).

## 1. Setting and result

Use [Separated Probe §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/separated_probe.md)
and [Frames §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/frames.md) with all
their original hypotheses. In particular take the fitted massless
$SU(2)$ adjoint half-overlap, one Majorana field, periodic gauge,
all four antiperiodic spin seams, the original orientation,
positive exponent, trivial center, zero angle, Wilson weight and
smooth collar. The bracket integrates the gauge field and the
complete common auxiliary history before the vacuum factor, with
one original signed division. Keep the cited analytic inputs,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the strengthened common increasing schedule on the stated
coupling and zero-energy selections, at fixed chosen physical
period $d$ and fixed retained resolution $s$ on one plateau,
with $N$ arbitrarily late there. The period limit comes later.

Use $x=x_N\asymp\beta_N$, $a=a_N$, $q=a/\beta_N$,
$u=\lceil N^\theta\rceil$, $0<\theta<1$. Write $P_N$ for
polynomial costs in $1+x$ and $\epsilon_N$ for errors bounded
by $C_p(1+x)^{-p}$ for **every** fixed $p>0$. Fix $Y\ge1$
with $\log Y=o(u)$. Allow costs $C_*=P_NY^C$, with fixed
powers allowed to change. An error bounded by a fixed such
cost times $L^{-\delta u}$, $\delta>0$, is rapid. Here $L$
is the fixed plateau ratio. All constants are at this fixed
stage of the schedule.

Fix a positive upper bound $b$ on the **total number of complex
slots** in a coefficient. Include the fixed remaining retained
coordinates when estimating an entire output ket. Take
$$
   r=\lfloor b/4\rfloor+1,\qquad K=\lfloor b/2\rfloor,\qquad
   J_0=6(K+r).
$$
Let the two exact kernel dimensions be $2k_+,2k_-$ and put
$k=k_++k_-$. If $k>K$, all the coefficients in question
vanish by saturation. In what follows suppose $k\le K$.
Choose a height $t_0$ with $t_0\le Ca$ and $q/t_0\le C_*$.
Let $W_\pm^0$ contain the kernel and all positive quaternionic
lines of $|D|$ with heights $c<t_0$ on the respective signs.
The number $n$ of these positive lines on either side is
**unrestricted**. In decreasing inverse order denote their
heights by $c_1\le\cdots\le c_n$ and use paired singular bases
intertwining the mixed form at equal heights.

On a measurable event $\mathcal E$ require the following.

* On one sign use the whole $W_\pm^0$. On the other use just
  the kernel and the first $\min(n,r)$ lines. Either choice of
  signs is allowed, and it can vary with the draw.
* For each of the two designated spaces every unit vector has
  norm at least $\nu$ outside any union of at most $J_0$
  physical balls of radius $H$. Here $0<H,\nu\le1$ and
  $H^{-1},\nu^{-1}\le C_*$. When a tie straddles the end of
  the short list one may use any paired subspace of the tie
  satisfying the condition. The actual height masks always
  keep the **entire** tied space.

Then the rapid comparison (1) of Frames holds on $\mathcal E$
for all fixed lists up to the stated slot count, with independent
sharp positions on the original spectrum. This includes the
original bare unit contacts. On the part with sufficiently many
very small lines, even the **absolute variation itself** is
rapid, without a discrepancy, for arbitrary chiral rows of norm
at most $\sqrt q\, C_*$.

The [dual-profile bound](../mass_gap_d01_unbounded_rank_exact_dual_bulk_dec29/d01-actual-diffuse-unbounded-low-rank-dual-profile-opposite-payment-dec29.md)
and its [bulk extension](../mass_gap_d01_unbounded_rank_exact_dual_bulk_dec29/d01-actual-stable-diffuse-bulk-unbounded-rank-opposite-payment-dec29.md)
use spare singular powers with a test that annihilates unused low
directions. We use the same spare-power principle. To get a
measurement here, first select one side and **then take the
actual image of its selected rows**. This keeps all the
unselected low directions in that image. It avoids a full
dual frame or a bound on its trace. To sum the sharp slots
we use an orthogonal split at the last selected singular line,
also when it lies in a tie.

## 2. A threshold for the two cases

Put
$$
             D_*=\exp\sqrt{u(1+\log Y)},\qquad t_1=t_0/D_* .
$$
Then $\log D_*=o(u)$ and $C_*D_*^{-1}$ is rapid for every
fixed cost above. Indeed $\log D_*$ dominates both $\log(1+x)$
and $\log Y$ by factors tending to infinity. If there are fewer
than $r$ positive lines strictly below $t_1$, use the original
finite-rank theorem of Frames §5 at $b_0=t_1$, with $Y$
enlarged to $Y D_*$. Both required low spaces are subspaces
of the spaces in §1, and the line count is at most $r-1$.
The ball budget in §1 is sufficient, including for an unbalanced
kernel. All losses in this case are absorbed by the rapid
rate with this enlarged choice. The count includes multiplicity,
even when the window ends at an exact tie.

For the rest of the proof restrict to
$\mathcal E_+=\mathcal E\cap\{n\ge r,\ c_r<t_1\}$.
Every $C_*$ in this case refers to the **original** $Y$, with
no $D_*$ in the allowed costs. In particular $q/c_r\ge
D_*/(t_0/q)$, where $t_0/q\le C\beta_N$.

## 3. A source lower bound on the full low image

Let the shorter designated space have plus sign. Write
$Z=qX$ where $X$ is the original centered mixed inverse,
zero at the kernel, and write $Z_0$ for its restriction
to all positive heights below $t_0$. Use the transpose
convention of [Edges (1)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
Let $K_\pm$ be paired orthonormal column bases of the kernels,
$L_+$ one for the first $r$ positive plus lines. Choose
$k_++r$ unit plus row pairs $U$ on disjoint regions by the
construction of Frames §5. Their restriction to $[K_+,L_+]$
has least singular value at least $\sigma$, $1/\sigma\le C_*$.

Within these measured rows use a paired unitary rotation
$U=(U_c;U_f)$ with $U_f K_+=0$ and $U_c K_+$ square of
size $2k_+$. Its least singular value is at least $\sigma$.
Also $U_f L_+$ has least singular value at least $\sigma$.
For this last fact use the adjoint lower bound of the full
square restriction on vectors supported on the free rows.
Equivalently its bottom diagonal block is the restriction
after orthogonal removal of the compulsory columns.

The $2r$ rows of $F_0=U_f Z_0$ have complex singular values,
in decreasing order, satisfying
$$
     s_{2j-1}(F_0)\ge s_{2j}(F_0)\ge \frac{\sigma q}{2c_j},
                       \qquad 1\le j\le r.                         \tag{1}
$$
To see this, restrict the input of $F_0$ to the conjugate
minus partners of the selected lines. On that subspace the
matrix is $U_f L_+$ times the selected diagonal skew blocks
of singular values $q\sqrt{1-c_j^2}/c_j$. Use the min–max
bound for multiplication by a bounded-below square matrix.
Restoring the other columns only adds a positive semidefinite
matrix to $F_0F_0^\dagger$. In particular no subtraction by
an inverse at the next low height is needed.

Write $F_0=T Q^T$ where $Q$ is an orthonormal column basis
of the span of the **transposes** of these rows. This span
is a paired subspace of the full positive minus part of
$W_-^0$ by the paired block form of $Z_0$. The columns of
$Q$ lie in the *physical* minus space in our convention
$Z_0=L_{+,0}D_0 L_{-,0}^T$. Since $Q^T\bar Q=1$,
$T$ has exactly the singular values in (1).

Now select $k_-+r$ unit minus row pairs $V$ on the subspace
$[K_-,Q]$ by the same spatial construction, excluding the
regions already used by the plus tests as well. Its dimension
is $2(k_-+r)$ regardless of $n$. The ball condition transfers
from $W_-^0$ to this subspace. Both families used together
need at most $2(K+r)$ cells. Decrease $\sigma$ if necessary
to use a common lower bound. Rotate to $V_c,V_f$ as above.
The free block of the mixed form is
$$
    U_f Z V_f^T=T(V_f Q)^T+U_f(Z-Z_0)V_f^T .
$$
The first term has the lower bounds of (1) times $\sigma$.
The second costs at most $q/t_0$ in operator norm. Since
$c_r/t_0<D_*^{-1}$, the loss is eventually at most half the
smallest displayed lower bound. Thus every complex singular
value at positions $2j-1,2j$ is at least
$\sigma^2 q/(4c_j)$.

Expand the determinant of Frames (3) along the compulsory
columns after these two rotations. Its modulus is the product
of the two compulsory determinants and the free determinant.
The price of each compulsory determinant is at most an inverse
power of $\sigma$ in the lower comparison. The whole determinant
has unchanged modulus on returning to the original unrotated
region rows. Consequently, with $p_\perp=\sqrt{|\det{}'D|}$,
$$
 M_r=p_\perp q^k\prod_{j=1}^r(q/c_j)^2
    \le C_* P(\sqrt q\,U,\sqrt q\,V),
       \qquad [\mathbf1_{\mathcal E_+} M_r]\le C_*.               \tag{2}
$$
Here $P$ is the complete signed coefficient of the displayed
paired families. The last inequality uses the unmeasured
Separated Probe (1), §6 on the unrotated $k+2r$ separated
slots of complete lines, with separation comparable to $H$.
The measurement can depend on the draw since the estimate
is dominated by the same deterministic positive source sum.
No choice of basis must be propagated through a gauge step.
When the short space has minus sign, transpose the mixed
matrix with its order sign and interchange the roles.
When $k_\pm$ vary, sum over only the finitely many relevant
counts. There is no sum over choices of singular directions.

The argument only needs the ball condition on the second
space for the actual $[K_-,Q]$ constructed above, with the
previously selected plus regions excluded. The full-space
condition in §1 provides this without an extra compatibility
test between the choices.

## 4. Uniform summation in the remaining ranks

Write $D=q/c_r\ge1$ on $\mathcal E_+$ for large $N$.
Normalize every row by $\sqrt q$. Each coefficient on the
original rows has common factor $p_\perp q^k$ with $2k$
complex kernel slots and mixed pairs priced by $Z$.

Split into the kernel, the selected $r$ lines and the rest.
If the height $c_r$ is tied across the last two groups,
split its projector once using the paired singular bases
chosen above and the corresponding subspaces on both sides.
The mixed contractions between the two groups vanish
identically. This expands each physical slot into at most
two pieces at that tie, and a triangle inequality gives an
upper bound on the original whole-height variation. The
proof never prescribes a partial tie mask in the physical
reading.

For the selected slots there are at most $r$ distinct positive
heights. A nonzero selected determinant with $j$ complex
mixed pairs is bounded by the product of normalized row norms
times
$$
                   \left(\prod_{i=1}^r(q/c_i)^2\right)
                                  D^{-(2r-j)} .                    \tag{3}
$$
Indeed use the leading $j$ exterior singular values and bound
them by the leading $j$ entries of the list of the $q/c_i$
each repeated twice. Each omitted entry is at least $D$.
Each kernel minor is bounded by its row norms. On the
remaining positive block the operator norm is at most $D$.
For each matched pair there the absolute sum over all heights
is at most $D$ times its two row norms by orthogonality, even
if both positions were independently selected. Expand only
this block into matchings as in Frames §4. Unmarked slots
can be expanded too. A bare unit contact has absolute sum
at most $q$ times the two row norms and can be bounded by
the same $D$. Contacts on zero wedge to zero against a full
compulsory top.

The total number of complex pairs charged in (3), the
remaining part and the contacts is at most $\lfloor b/2\rfloor$.
Only boundedly many partitions, selected heights and
matchings were counted. Thus on every such draw the entire
ordered absolute variation is at most
$$
    C_* M_r\,D^{-\left(2r-\lfloor b/2\rfloor\right)}.              \tag{4}
$$
The exponent is positive. Combine (4) with (2) and
$D^{-1}< (t_0/q)/D_*$ to obtain a rapid bracket. This proves
the many-line assertion and, by triangle together with §2,
the full comparison on $\mathcal E$.

One can apply (4) to the empty exterior input and all retained
coefficients, taking $b$ large enough for this fixed output.
The event with very many ultrasoft lines then has rapid weight
in the actual future norm $\Lambda=\|\mathcal W_s(\varnothing)\|$
on this spatial class, and in the vacuum norm $p_0$.
The same statement holds for its fixed ordered insertions
with the stated bounds. This is an original normalized source
estimate, including singular draws. It does not supply the
spatial assumption itself.

For example, if $\log Y=o(u)$ and $t_0=q$, one may test
radius $Y^{-1}$ and outside norm $Y^{-1}$ even for arbitrarily
growing rank. A positive lower bound on an entire-site
observer Gram, a predictor approximation and a uniform bound
on the number of heights are all unnecessary on this class.
A genuine obstruction would be concentration of a unit vector
on the required side within the small union of balls or
failure of the required simultaneous choices. There is no
probability bound for that complementary event here.

Signed by OpenAI Codex GPT-6 under Li Botao.
