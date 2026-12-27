# The six equation and current coefficients on the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Breaking (1)–(11)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts (1)–(3)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Rows (1)–(4)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Supercurrent (4), (7)–(14)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Columns (2)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Regular (1)–(3)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Stretch (1)–(3)](overlap_channel_jets_dec27.md)
  **f532d69f290cbbb67c71d1d9fc28090c45821dc8**.
* [One step (1)–(4)](overlap_channel_step_dec27.md)
  **328d10ad20e7a524510b4b4fa05ad884f96c83eb**.
* [Transport §§1–3](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Jets (1)–(7)](overlap_regulator_jets_dec27.md)
  **2e87e557dde4e78770cd8285c1c4b6620f25e8f2**.
* [Integrated (2)–(9)](overlap_regulator_step_dec27.md)
  **5cdfc0906422c190f402475b07b9f321b0151269**.
* [Series (6)–(8)](overlap_regulator_series_dec27.md)
  **846a39c71e69c3248e3d7b912c5f57b4b6e2c7f9**.
* [Support §§2–4](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Weights (1)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Bands §§1–3](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.


## 1. A common choice of depths

Use Transport §1. In particular keep the
original fit on every retained period by
Common (1), including its almost-every-coupling
and zero-energy selections. Write $a_s$ for
the mesh at level $s$, $M_{i,s}=a_i/a_s$ for
$i\le s$, $x_s=x+(11/(3\pi^2))\log M_{0,s}$
for the reference inverse coupling, $S_s=
\exp((\log\log x_s)^2)$ and $t_s=S_s/\sqrt{x_s}$.
The bare depth is $N$ in this schedule and
$\beta_N$ is the common bare inverse coupling
before subtraction of the collar shift. Let
$j=J_N$, $h=h_N$ and $L=L(j)$ be the index,
slot weight and step ratio there.

In the residue construction of Common (4)
select the depth in each plateau far enough
that the following interval has index $j$ and
weight $h$ throughout, with no change of ratio
on its internal steps,
$$
    N-m_*\le s\le N,\qquad
        m_*=\left\lfloor\frac{\log M_{0,N}}{3\log L}\right\rfloor .
                                                                    \tag{1}
$$
Indeed, as a function of the number of steps
since the end of the preceding ramp, the
quantity inside the floor is one third of
that number plus a fixed constant on this
plateau. There are arbitrarily late admissible
depths in its residue. Extend the plateau
past the chosen depth as in Common. This
choice precedes all further subsequences.
It implies
$$
   x_s\ge (2x_N+x)/3,\qquad 1\le t_s/t_N\le\sqrt{3/2},
       \qquad x_N/4\le\beta_s\le2x_N
$$
on (1), by monotonicity at large $x$ and
Step. Include the pre-ratio bounds below
in Breaking (1), the fixed-ratio ones in
Regular (2). This strengthens the delay
requirements by finitely many at each index.
Use $C_j$ for the former constants and $C'_j$
for the latter, which may contain the chosen
ratio, neighboring data and the weights.

In the plus output, charge $-1$ of Rows,
let $w^i$ be the vector of Breaking (7)
for part $i$ of the six, in the order
$(v_1,v_2;x_1,x_2,x_3)$ of Supercurrent (4).
Here $v$ tests the two currents on the
positive profile derivative and the last
three entries test the field stencils of
Supercurrent (7). Use the equation and
divergence coefficients $e_N^i,\kappa_N^i$
of Parts (2), and the relative link coefficient
$q_N$, positive first coefficient $k_1$ and
current vector $\hat u$ of Breaking (8).

**Theorem.** Uniformly in the retained period
beyond the onsets of Common, for each of the six,
$$
 \boxed{\displaystyle
  |w^i|+|e_N^i|+|\kappa_N^i|
       +|q_N-1|+|\hat u/k_1-(1,0)|
          \le C\,S_N^{1/4}/\beta_N .}                              \tag{2}
$$
The same holds in the reflected channel.
In particular for each $\epsilon>0$ the
right side is at most $C_\epsilon
\beta_N^{-1+\epsilon}$, since
$(\log\log x_N)^2/\log x_N\to0$. The
second components already have the stronger
physical limits of Weights (2). No identification
of all five entries between the two schedules
of Common is used.

## 2. Decay of the stationary comparison

Follow Jets §1 at the top of (1). Omit the
divisor $ht_N$ in the ordinary coefficients.
Use $G$ for the one-open Taylor list of
degrees one to three without an explicit
squared coupling, $Q$ for the flat three-open
list including its coupling. The opening
at startup uses the **raw** wedge. The
full input to the integrated step below
will include all the other terms. Use
the profile norm of Breaking (3) and the
true length norms $(1+r)^3 e^{c'r}$ of
Stretch, with $r$ the summed distances
to the root and $c'>0$ chosen separately
at the successive orders as there.

The initial linear readings of $G$ vanish
in ordinary coordinates. In the product
error one differentiated factor is constant
on either test. The linear curl is closed
in the Bianchi test. The linear Wilson
force and the central derivative agree
on affine closed curls. On the cover
$2D-K$ kills constant and affine spinors
at flat links, with $D$ the half-overlap
and $K$ the central Dirac difference.
The profile at the root gives no affine
reading. These are the calculations of
Jets §2 on the same microscopic stencils.
The differentiated collar and the overlap
variation have no $G$. Only the last
can have $Q$ at startup. Its constant
three-spin reading is zero by Supercurrent,
Lemma 2. The one-slot corrections and
the internal one-pair contribution at
flat links vanish by the lack of a
color-invariant covector.

Apply the stationary propagation of Stretch
§§1–3 with the full incoming bands, including
the production term (2) there for $Q$.
For this paragraph multiply the child sum
by $\sqrt L$ at every step, also at the
first. The argument in Stretch starts
below the bare end. The first application
here uses instead the bare flat rows of
Jets (2), with the same polynomial tests
by Bands §3. Its higher derivatives are
the finite startup ones of Jets §§3–4.
The sums of chains of block powers have the
spare exponential of Breaking, Lemma 1,
including one marked link derivative.
Take the same finite rate decreases for
the startup and subsequent rows. Thus
the first step costs a fixed $C'_j$, and
the lower and five leading readings stay
zero by the individual child tests of
Stretch §2. This use of the tests is on
the cover.

For the subsequent steps the normalized
linear norm contracts by $C_j/L$ with no
forcing, by Stretch §2 since there is no
representative of a nonzero reading to add.
The norms of orders two and three in based
curvatures have diagonal coefficients
$C_j L^{-1}$ and $C_j L^{-3}$ by Stretch §3.
The norm of $x_N Q$ has diagonal coefficient
$C_j/L$. The new term in it uses
$x_N/\beta_{s+1}\le4$ and the first tensor.
Each off-diagonal bound is $C'_j$ times
the sum of earlier norms in this order.
This is linear in the mark, since the
stationary background and every wave and
coupling fit are unmarked.

For precision, multiply the four norms
after $m$ steps by $L^{m/2}$. Each new
diagonal coefficient is at most
$C_j/\sqrt L\le1/4$. If the previous
norms in the ordering are bounded by
$B$ in these units, summing the recurrence
for the next one costs at most its initial
bound plus $4C'_j(3B)\sqrt L/3$. Start this
induction after the first step. Undoing both
normalizing factors proves for the lists
with ordinary child sums at level $N-m$
$$
 \|G\|+x_N\|Q\|\le C'_j L^{-m},\qquad 0\le m\le m_* .              \tag{3}
$$
No power of $C'_j$ growing with $m$ occurs.
Realize these lists as the regular comparisons
$H_{N-m}$ for $m\ge1$, restoring $1/(ht_N)$.
Apply the short-chart cuts and reading
corrections of Stretch §3 separately to
the cover result at each level. They cost
at most $C'_j e^{-c'_j b_{N-m}}L^{-m}$
in the ordinary norms, with
$b_s=\lceil(\log x_s)^2\rceil$. They make
the readings exactly zero. The resulting
array norm is at most $C'_j L^{-m}$ by
(1) and the one weak factor in a completed
one-slot term.


## 3. Integrating the actual rows

Write $T_s$ for the one-mark transfer
of Breaking. Put $m=N-s-1$, and use
$H_N=b_i^{(-)}$ with the **entire**
raw insertion and divisor at startup.
At the prescribed parent $o$ we have
$$
 \left\|
   \sum_{\substack{u\ {\rm over}\ o\\\mathrm{children}}}
                  T_s H_{s+1}^u-H_s^o\right\|
       \le C\,\beta_N^{-1} S_N^{1/8} L^{-m},
               \qquad 0\le m<m_* .                               \tag{4}
$$
This is in the array norm of One step (1).
Here are the details of applying that
estimate when the readings are zero.

For $m\ge1$ take the one-step proof with
the ordinary lists entering at $s+1$,
of sizes (3), and the divisor $ht_N$
throughout. That proof estimates the
actual difference by the size of the
lists, prior to bounding this size by
the top reading of a column. In particular
one does not set $c=0$ on the right of
One step (1) for a nonzero array.
With $g=x_{s+1}^{-1/2}$, (2) there uses
one mark, so its first term costs at most
$$
 C'_j(1+b_{s+1})^{C'_j}
            (\|E_{s+1}\|+|z_s|)L^{-m}
$$
by the normalized derivative estimate on
the two read lists, where $E$ is the
regular input and $z$ the wave. This also
bounds the single scalar occurrence with
no extra derivative on its coefficient.
Its remaining term is $p_s g^3 L^{-m}$
with $p_s$ an allowed polynomial of Regular
§1. In (3) there the zero-wave calculation
before division costs
$$
 \big(p_sg^4+C'_j(1+b_{s+1})^{C'_j}g^2t_s\big)L^{-m}.
$$
Indeed its stationary cubic tree is exactly
the recursion for $G$, and the connected
one-pair term on three open ends is the
production term in §2. The remaining linear
term at inverse coupling has at least one
coarse argument. All Taylor remainders,
including the signed changes of short
tests and the corrections at the two ends
of the step, have the same input factor.
The factors $\sqrt L$ on both outputs
of the stationary operation in Stretch
are omitted on both outputs here. Use the
common linear placement of One step §1.
No size estimate is needed on a sum of
unmatched supports after changing its
placement.

At $m=0$ the one-slot calculation uses the
raw open projection at the fixed fine links,
as in Integrated §§2–3. Its zeroth coefficient
vanishes and the differentiated remainders
through $R=j+1$ have the bound in One step
§3 by the differentiated chain sums in
Breaking, Lemma 1. For the explicit
$4/(\beta_N-2\kappa)$ in the overlap
variation, with $\kappa$ the collar slope,
the flat three-open term is already in
(3). Transfer with the raw contraction
on the three ordered letters, or first
project on the bare wedge with its internal
pairing and then use the projected
contraction. Integrated §2 gives equality
on the ordered word. Include just one
of these computations. The two explicit
one-slot terms of Supercurrent (9a) and
the resulting one-slot term from a pairing
start at a link argument. Their first
moments and the first variation of the
three-open term therefore cost at most
$C'_j(1+b_N)^{C'_j}g^2t_s$ before division,
by Integrated §5. Higher remainders cost
$p_s g^4$. This uses the absence of a
flat one-slot covector also after the
contraction. The constant three-slot
coefficient cancels in a connected moment
with an additional unmarked vertex.

For the collar use Support §4 on the
successful test. Its explicit multiple
$-2\kappa/(\beta_N-2\kappa)$ of the Wilson
row has the same bound before division,
since the force vanishes at identity.
The remaining face terms and all failed
inputs use the differentiated weight of
Breaking, Lemma 1 and the hit estimates of
One step §2, including the preliminary
regular and exceptional arrays in Regular
(1). At this first step the common chart
can be used on the cut block chains just
as on the cut attached lists of One step
§1. The true-length tail has the spare
exponential of Breaking, Lemma 1. No
quotient by the pointwise vacuum occurs.

After division use $t_s/t_N\le\sqrt{3/2}$,
$g/t_N\le\sqrt{3/2}$ and Regular (1).
The total is at most
$$
 L^{-m}\left[
   C'_j(1+b_N)^{C'_j}(1+S_N^{1/32})g^2+p_sg^3
          \right].
$$
Use Regular (2), increasing the finite
constant and taking exponent $1/32$ on
the fixed polynomial. Since $g^2\le
3/\beta_N$ this gives (4). In particular
no Taylor expansion of a residual
interaction at a higher order than its
available derivatives is required.

## 4. Ordered ascent

Starting with $G'_N=0$, split off $H_s$
at each of these steps, read the difference
after removing the previously carried
columns, call its reading $z'_s$ and
subtract $\mathcal D_s[z'_s]$ to obtain
the unread $G'_s$. These columns are those
of Breaking (4) on the full history.
At the first step $z'_{N-1}$ includes
the transported bare reading. This follows
also by splitting $H_N$ into its column
and unread part **prior** to transfer, by
linearity. Include no separate bare term
in the following ascent.

By (4), Breaking (5) and the reading
and subtraction bounds of Transport (4),
$$
 |z'_s|+\|G'_s\|
   \le C_j L^{-3/2}\|G'_{s+1}\|
      + C_j\beta_N^{-1}S_N^{1/8}L^{-(N-s-1)} .
$$
Multiply by $L^{N-s}$. The homogeneous
coefficient is at most $1/4$, so
$|z'_s|+\|G'_s\|\le C'_j
\beta_N^{-1}S_N^{1/8}L^{-(N-s)}$.
The ordered inverse
$(\mathcal M_s\cdots\mathcal M_{N-1})^{-1}$
costs at most $(4\sqrt L)^{N-s}$ by
Breaking (6). Below $N-m_*$ use the
ordinary zero-reading recursion starting
from $H_{N-m_*}+G'_{N-m_*}$, of size
at most $C'_j L^{-m_*}$. After the lift
through the upper steps, every further step
gains $4C_{J_l}/L_l\le1/3$, with
$L_l=L(J_l)$ on the step from $l$ to
$l-1$. Thus
$$
 \begin{aligned}
 |w^i|&\le C'_j\beta_N^{-1}S_N^{1/8}
       \sum_{\substack{1\le m\le m_*\\\mathrm{upper\ steps}}}
                  (4/\sqrt L)^m\\
 &\quad +C'_j(4/\sqrt L)^{m_*}
             \sum_{\substack{m\ge1\\\mathrm{further\ steps}}}3^{-m}.
 \end{aligned}                                                     \tag{5}
$$
Take $4/\sqrt L\le L^{-1/4}$.
The last power in (5) is at most
$L^{1/4} M_{0,N}^{-1/12}$ by (1).
Absorb the finite constants by Regular
(2). This proves the bound on $w^i$
in (2).

By Series (7) on the actual stencils and
linearity in this schedule,
$$
 w(\mathcal E_2^{(-)})=(0,0;0,0,1)
       -w^{\rm force}-w^{\rm collar}-w^{\rm overlap}.
$$
Here $\mathcal E_2$ is the gauge equation.
The clover derivative $O_3$ is its own
third field column. The last coordinate
of the displayed vector has modulus at
least $1/2$ eventually. Divide $w^i_{x_3}$
by it to get $e_N^i$. Take the difference
of the first two field entries and the
two profile entries on
$w^i-e_N^iw(\mathcal E_2^{(-)})$ to get
$\kappa_N^i$. In particular
$$
 \big|\kappa_N^i-
       ((w^i_{x_1},w^i_{x_2})-(w^i_{v_1},w^i_{v_2}))\big|
            \le C\,S_N^{1/2}/\beta_N^2 .                          \tag{6}
$$
Parts (3) gives (2) upon summation.
These are coefficient estimates. The
upper bound in Transport (2) can grow
faster than $\beta_N$, so (2) alone
does not discard a completed equation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
