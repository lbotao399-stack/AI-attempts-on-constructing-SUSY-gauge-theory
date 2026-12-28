# Charge estimates for ordered insertions at different resolutions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Release §§2–4](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Substitution §§1–2](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Networks §§2–4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.

## 1. Separate charge losses

Use the actual columns $B_s$ of Retained on the original
gauge and history integration $d\mu$ with vacuum integral
$\mathcal Z$. The observation level $t$ is fixed and
sufficiently large, the selected period $d$ fixed, and
$$
 m_s=a_0/a_s,\quad M=m_N,\qquad
 y=x_N=x+\frac{11}{3\pi^2}\log M,\qquad
 T=\exp(y^\tau),\quad 0<\tau<1 .
$$
Let $r_0$ be the first level with $m_{r_0}\ge T$.
As in Mixed §1 every level $r\ge r_0$ has
$x_r\ge c y^\tau$. Use the original signs including
the seam lifts. On a fixed number of levels $s\ge r_0$
allow a fixed number of **blocks**, each with its own
level $s$. A block at $s$ consists of $k$ specified
centered coordinates, covered by a connected list of
$n$ balls of radius $b_s$ as in Block (1). One may
also use a bounded number of individual microscopic
coordinates, each at $N$, including coordinates in
small clusters. Use polynomial bounds in $y$ on $k$
and $n$ with any fixed powers. The constants below
are independent of the degrees and covers in that
range. For an action at $N$ in this statement only
bounded counts of original coordinates are needed.

Select some of the blocks as follows.

* Each selected block has odd degree. The supports
  of any two selected blocks and of each selected
  block and the unselected coordinates are at a
  fixed positive periodic physical distance. No
  condition concerns two unselected blocks. A
  bounded microscopic list on one small cover can
  itself be one selected block.
* In particular allow no selected block. For that
  bound no separation is needed.

At an arbitrary subset $\mathcal R$ of levels
$r_0\le r<N$ require a failure $F_r$ of Flags
on a prescribed ball of at most polynomially many
sites in $y$. Use at most one such demand at a
level and omit levels of new blocks for now.
Write $\chi$ for the product of those failures and
$\mathcal S$ for the sum of the $S_r^{3/2}$ there.
As in Mixed let $T_{J;I,t}$ be the exterior vector
at $t$ from the indicated lists, with the auxiliary
coordinates inserted on the incoming ket at their
respective levels. In the following products each
factor uses the level, degree and cover of its own
block. With $h_s$ the slot weight and $D_0$ as in
Block §1, we have
$$
 \begin{aligned}
 \frac1{\mathcal Z}\int\chi\,\|T_{J;I,t}\|\,d\mu
 &\le C y^C e^{-2\mathcal S}
   \prod_{\mathrm{blocks}} e^{C_0 n}(h_s/D_0)^k
   \prod_{\mathrm{selected\ blocks}}
              (m_{r_0}/m_s)^{7/5}.                               \tag{1}
 \end{aligned}
$$
Fixed individual microscopic coordinates can be
charged in $C y^C$. $C_0$ is a fixed cover constant,
independent of the choice of the late ratios. Uniform
bounds are meant after the eventual starts of the
cited estimates. The gain in (1) depends on parity
**within each isolated block**, including for an
even total degree.

## 2. Proof before the square root

Pull the centered lists back in order by the rows
of $B_s$. Composition of these columns on this
single history is exact by Substitution. Apply the
two complementary positive readings of Block (2)
to the combined list. They do not require orthogonal
rows. On each factor separately enlarge colors
before integration. A selected coordinate in the
reading gives one even pair of charge two modulo
four. Insert all pairs of a given block belonging
to this factor together under one square-zero
variable, at its own level. The resulting variable
is even, and has charge two if and only if the
number of these pairs is odd. A block with no
pairs in the factor is omitted.

**Size without the last product of (1).** For
$k'$ slots in this doubled list the first-push
cost per block at unit radius is bounded as in
Block (3)–(5) by
$$
              p_{s-1} e^{C_0 n}(h_s/(4D_0))^{k'},                 \tag{2}
$$
where $p_{s-1}$ is a scale polynomial. The following
details about concurrent blocks matter.

At one step take the induced order of all new
slots on one raw list, keeping each block's
label and cover. In a fixed color choice equal
raw coordinates give zero. Otherwise a sender
specifies its target coordinate and one of the
same three lists, including on a different
block. The per-slot open and contracted bound
is Block (4). There is no multiplicity equal
to the number of ways to pair the slots.
Use a common union for the Gaussian reads.
The six differentiated slots, the moments and
anchor moves cost one fixed polynomial in the
total cover and degree and the step parameters.
The cover powers are paid by fixed exponential
reserves on each input and the degree powers by
a fixed factor per slot. At most six exceptional
slot costs need a scale polynomial. An older
marked input has total cost at most $y^{-4}$
at the radii below. Its hit sum therefore fits
the small series of Mixed §2. For several new
inputs at once, root at one of them, bounding
each other by its full sum in the hit bound.
The same exponential divisor pays the choices
of children of an unmarked vertex. For the
fixed number of distinguished vertices the
extra choices cost fixed powers of the size
of the tree, paid by the unused geometric
ratio in Block §2. Thus a coefficient using
several new blocks costs at most the product
of (2), enlarging the scale polynomial by a
fixed power. One may use different connected
covers for disjoint blocks. No cover of their
union is charged as an **input**.

Give each new block radius $y^{-C}$ divided by
(2), with the fixed exponent large enough for
the sum at that step to be at most $y^{-6}$.
Use the fixed-site radii of Mixed §2 at $N$.
Record supports of extracted numbers at extraction.
The total marked norm stays below $y^{-4}$ by
Flags (4)–(6), taking smaller radii if needed.
The sum of the unmarked inspection additions is
less than any power $y^{-A}$ for fixed $A$ by
Mixed §1. The finitely many inverse powers in
the radii and the endpoint polynomials fit in
$C y^C$. Use cover exponent two and a spare unit
on the last step producing each output, as in
Release §3. This proves the uniform estimate at
the scaled radii, without any charge gain.

**Removing connected terms between separated
blocks.** Until level $r_0$, discard an increment
or newly extracted scalar involving the label of
a selected block and that of any different block.
Apply this only at and below the step where
both have been inserted. The transported positions
of both are retained on that output. At a level
$r\ge r_0$ their distance is at least $c m_r$
in site units by the physical separation and
the bounded error of taking ancestors. Thus
the total error after the remaining steps at
the scaled radii costs at most
$$
           C y^C e^{-c T/b_N} e^{-2\mathcal S} .                    \tag{3}
$$
Indeed spend the spare cover at the step of
the first discarded term, including the support
of a number at that step. Use the difference
estimate of Flags (2) for the subsequent
steps. At a subsequent block insertion the
same rooted estimate proving (2), with one
marked input distinguished for the difference,
bounds the difference multiplier by a fixed
polynomial after applying the radii. There are
only finitely many such steps. The earlier
inspections keep their inflated radii, so the
factor for extracting every failure is still
present. At the level of a single inspection
one virtual variable can occur on two disjoint
increments. Its idempotent product of Flags (3)
remains submultiplicative at radius at least
one. The deletion just made concerns connected
increments, never products in the restored
exponential or packing. In particular it does
not require independent failure events.

**Different radii for the surviving charges.**
Follow any selected block with odd pair count
in this factor. Until $r_0$ each remaining
increment containing its variable has that
charge two, because it can meet only neutral
inspections and unmarked inputs. It cannot give
a number. Its total cost contracts on each
ordinary step $r\to r-1$ by at least the
power $L_r^{-14/5}$ of Mixed (4), with
$L_r=m_r/m_{r-1}$. More precisely increase
the radius of this label after the step by
$L_r^{14/5}$. The new cost then does not
exceed the old one. The proof of Mixed (4)
roots at this label in the total norm. It
uses $2C_j L_r^{-3}$ for the inspected linear
term, the scale polynomial times $x_r^{-1/4}$
for further inputs and $2e^{-S_r^{3/2}}$
for terms with the new inspection variable.
Here $j$ is the step index of Step. These are
the very bounds at the enlarged **incoming**
radii of other labels because the marked costs
remain small. Alternatively the other charged
labels have already been excluded in a connected
term containing this one. The finitely many new
block steps can omit all radius increases,
at cost a fixed product of step ratios to
fixed powers, at most $C y^C$. This proves the
smallness inductively, using $y^{-6}$ per
insertion and finitely many labels. Continue
below $r_0$ without further increases or
deletions. A fixed coefficient at the final
extraction uses each of these radii once.

After undoing radii the gain for each such
label is $(m_{r_0}/m_s)^{14/5}$. Cost (3)
also permits the product of all those gains
since $M^C e^{-cT/b_N}\le e^{-y^2}$ eventually
for every fixed $C$. This proves the required
positive reading estimate. Each selected
block contributes odd pair count to exactly
one complementary factor. Apply Cauchy–Schwarz
under $\chi\,d\mu$ in Block (2), then sum the
assignments. The $2^k$ choices fit inside the
factor $4^k$ from (2). This proves (1). The
argument uses positivity only for the initial
readings and the final inequality. The modified
connected arrays used to estimate a reading
need no positivity.

## 3. Several projected actions

At each intermediate block replace the coordinates
by a monomial of degree $k$ in the projected
particle and hole generators $E_P$ of Block §3.
Use different blocks at fixed positive physical
distance. Let microscopic coordinates or adjoints
be separated from each of these blocks by at least
$D$ in that block's units after taking ancestors,
where $D$ can be chosen to be an arbitrarily
large fixed power of $y$. For a selected block
also retain the fixed physical separation from
all other slots required in §1. The bound becomes
$$
 C y^C e^{-2\mathcal S}
       \prod_{\mathrm{blocks}} e^{C_0 n} h_s^k 2^{-k}
       \prod_{\mathrm{selected\ blocks}}(m_{r_0}/m_s)^{7/5},        \tag{4}
$$
allowing a fixed number of original adjoints
already assigned to output multiplication.
The latter are not among the unselected
centered coordinates of §1. Only the distance
$D$ in the action units is required for these
assigned adjoints, since they leave the
word before applying (1). For assigned
multiplications already on the extreme left
at the microscopic level no separation from
the other microscopic letters is required. For $j$ such assigned columns
one has the additional factor
$C_{\epsilon,t}M^{(-5/2+\epsilon)j}$.

Here are the ordering and tail details. Bound
the input degrees and covers by $y^B$ with
fixed $B$. Use the numerical kernel majorants
of Block §3 and first restrict displacements
to $y^{B'}$, with $B'>B+4$, taking $D>10y^{B'}$
eventually. Their enlarged covers have the
original centers with additional cost
$C(1+l/b_s)$ per move of length $l$, paid
by the numerical strip bound. Resolve equal
canonical coordinates within each block, with
at most $2^k$ terms. Move adjoints to the
left before pulling the remaining centered
coordinates down to the original list.
Between levels $s'\ge s$ any projected column
from the finer level has displacement from
its parent at $s$ at most $C(1+y)$ there
by the box sum in Networks §3, also on
subintervals. Hence reordering between these
blocks produces **no cross contraction**.
The same is true on moving a microscopic
adjoint past an intermediate block. Within
a microscopic list keep the exact contractions
in Mixed §3. Assigned column multiplications
start on the left of this list.

Each surviving adjoint gives its exterior
multiplication by a column to $t$. The norm
is at most $C_{\epsilon,t}m_s^{-5/2+\epsilon}$
by Block §3. A selected odd block therefore
either retains odd centered degree, giving
the gain of (1), or has a surviving adjoint,
which gives this gain with room for the
per-slot costs. Internal deletions save two
slot weights. As in Mixed §3 take $D_0$ there
above the pre-ratio kernel sums, including the
cover reserve and the ordering factors, with
$h_s\ge4D_0$ on these levels. Thus (1) proves
(4) for the short displacements. In particular
the columns carried all the way to $t$ are
composed on the **same** history.

For a term with a longer displacement spend
one further exponential unit in $l/b_s$ as
in Networks §3. Cross contractions now need
not vanish. Their entries are at most one
in magnitude by Retained (7) or the identity
on equal levels. With total degree at most
$C y^B$ the number of ordered contraction
choices is at most $\exp(C y^B\log(2+y))$.
For the remaining lists use (1) with no
selected blocks, covering even a shortened
list by the displaced cover of the original
block. The sum of displacement costs before
the extra gain is bounded by
$\exp(C y^B\log(2+y))$ times the displayed
slot and original cover costs by Step and
Block. Discard inspections at the cost of
at most $\exp(C y S_N^{3/2})$. Since
$b_s\le C(1+\log y)^2$, the extra factor
$\exp(-c y^{B'}/b_s)$ pays these losses,
all missing powers of $M$ and an additional
$e^{-y^2}$. This justifies the earlier
restriction also for unbounded block degree.
Missing inspections at a bounded number
of insertion levels can always be charged
by omitting those levels in $\mathcal S$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
