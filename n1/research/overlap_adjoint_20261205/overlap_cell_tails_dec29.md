# Small cells in the norm of the original sharp spectral coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2, E07.2 and Xu U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [e2fc2681774adf8dee2a0175cefb03b0f4b91b61](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use the fitted massless SU(2) adjoint Majorana half-overlap, periodic
gauge links, all four spin axes antiperiodic, the fixed smooth collar,
zero angle, trivial imposed center, positive exponent, original
orientation and one division by the physical vacuum. Include all ranks.
Use the selected increasing schedule at fixed physical period $d$ and
sufficiently late fixed output level $t$. Keep the cutoff limit before
the period limit. The results are conditional on the cited estimates,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120 and 126, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7, pp. 954–955, are used with the full
joint substitution. There is no independence assumption on overlapping
cells or on coordinates in a cell.

* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Borel (1) and items 1–5](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Density (3)–(4)](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Retained (1)–(3), §4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Positive readings (2)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Restoration (1)](overlap_division_small_dec24.md)
  **f96d956f87a57a263ab083e8f49b8460e0f8896c**.
* [Limits §2](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Several §§1–2](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Lines §§1–2](../mass_gap_d01_sharp_lines_20261229/sharp_lines.md)
  **b64c7b4ddf3110781e0f5daa069daf546a54ccb4**.
* [Opposite (1)–(5), (13)](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
  **c22a173acabe5ce4105ffd4e25899313eece8365**.

## 1. A bounded local test and the original source

Write $a=a_N$, $M=a_0/a$, $y=x_N=x+11\log M/(3\pi^2)$ and
$m_s=a_s/a$ as in [Means (1)–(3)](overlap_shrinking_means_dec29.md)
**3e3cf7065f4b697a8704ac3f0f717d492a8c4747**. At each fine site $v$
take any complex gauge singlet $H_v$ of modulus at most one on a
fixed finite stencil, Borel allowed. With deterministic weights put
$$
 U=\sum_{\substack{v\\\mathrm{fine\ sites}}}c_v H_v,\quad
 \sum_{\substack{v\\\mathrm{fine\ sites}}}|c_v|\le1,\quad
 \max_v|c_v|\le u^{-4},\qquad y^\alpha\le u\le M,\quad \alpha>0 .
$$
Here $\alpha$ is fixed. The mean is $\mathbb E_0 U$ of the original
unmarked vacuum. For any fixed number of prescribed ordered fine
coordinates $I$, including none, let $T_{I,t}$ be the whole centered
ket of Retained, on the original draws $d\mu$ with denominator
$\mathcal Z$. For fixed $\delta>0$ we prove
$$
 \mathcal Z^{-1}\int_{\{|U-\mathbb E_0U|\ge\delta\}}
             \|T_{I,t}\|\,d\mu
        \le C_{t,d,I,\delta}\exp(-c_\delta u^{5/2}).                 \tag{1}
$$
Constants are uniform in positions, weights and tests with the stated
range. Smoothness of the profile on a physical scale is not needed.

The case used below takes $u=\lceil y^{9/20}\rceil$. Then
$u^{5/2}\ge y^{9/8}$ and $u^2/y$ tends to zero. The first gain pays
for **all** positions and any fixed power of $M$ even before the gauge
integral. The second permits a cell estimate for the connection itself.

## 2. Keeping the constants independent of the moment

Use only evaluated, even scalar stencils and a bounded number of
the paired site bilinears of Positive readings. Use two moments in
distance, six ordered derivatives and cover exponent two. These are
the restricted orders of Local. This step concerns the sum of actual
bare inputs with positive radii in Connected (1). No high-dimensional
composite field is renormalized here.

Let $D$ be the supremum of the scaled input sum per anchor and $T$
its sum over anchors. On a step of ratio $L$ after the first, the
linear costs per anchor and in total are bounded respectively by
$$
 \tfrac12 L^{6/5}D,\qquad \tfrac12 L^{-14/5}T .                    \tag{2}
$$
Count the new scalar on the step that extracts it. Earlier scalars
remain outside the step. These are Local (4) with the child count
present and absent. In sums of two or more occurrences the bounds
are $p_sD^2$ and $p_sTD$ when $p_sD\le1/4$, enlarging the scale
polynomial $p_s$ once. If an occurrence of a designated type is
required, $T$ in the latter bound may count just inputs bearing
that type, with $D$ still the whole bound. Indeed root on one such
input. In Connected (3) at order $j$ this costs at most $j$ choices,
the total on that input and the hit estimate on the others, as
in Retained (3). Use
$\sum_{\substack{j\ge2\\\mathrm{marked\ occurrences}}}j z^{j-2}=(2-z)/(1-z)^2$ for $0\le z<1$, where $j$
counts marked occurrences. The derivation uses the unaltered tree
divisors, including when two slots carry the same site. Independent
label choices enlarge the absolute sum. The changes of order and
anchor in Local cost the same fixed powers of the cover size and
diameter. This proves the needed bound with constants independent
of the number of square-zero variables.

At the first step, with numerical inputs $D,T$ before stencil costs,
the corresponding order $j\ge1$ bounds are
$$
            (p D)^j,\qquad j p^j T D^{j-1}.                       \tag{3}
$$
Use Borel (1) at the actual first ratio. The following detail matters
because the coarse bound $\log Q=o(\log M)$ alone would not suffice
for $u$ polynomial in $y$. For the **unit** Borel envelope one can
take $p$ with $\log p=o(\log y)$. In Borel item 1 each stencil adds
a bounded number of arguments and a fixed cover per hit at fixed
ratio. The only slots in (3) are paired raw coordinates, with cost
bounded by a constant times $h_N^2$ per pair for slot weight $h_N$.
For items 2–4 take the union of held arguments in (12.6) of November
before differentiating. Density (4) bounds the differentiated marginal
divided by the marginal, after return of the Haar Jacobian, by
$$
 C_L(1+b_N+S_N+\operatorname{size})^C(1+|Z|)^{12}.
$$
Here $Z$ is the held Gaussian vector, $b_N,S_N$ are the cover radius
and large-field scale of Step. Its dimension is bounded by
$C_L(1+b_N)^4\operatorname{size}$. This costs one polynomial per
component after the Gaussian bound. Keep the hard arguments at their
values. The polynomial in the joined support uses the spare cover,
and the remaining powers, tree sums and rooting in item 5 are fixed
products of step polynomials per occurrence. There is no $y^{1/2}$
for differentiating a bare gauge value. All direction derivatives
have the input weights of Density. In particular the $1/g_{\rm step}$
from a held coordinate is already paid in Density (4). The bound on
the stencil value contributes one. By Step (3)–(4) the same estimates
hold with the varying index, with log cost bounded by a fixed multiple
of $1+(1+\log\log y)^3$ per occurrence. The change of exponent on
a step is made before summing its geometric series.

Choose $Q\ge2$ with $\log Q=o(\log y)$ dominating the following
finite powers of **single-step** costs. Require $Q\ge 16 L^{14/5}p_s$
on each later step, and $Q\ge 32 L^{14/5}(1+p)^2$ on the first.
Include the hit conversions in those costs. This takes a maximum
over levels, with fixed early constants, by Step (3)–(4).
No product over the depth is taken.

## 3. The common radius and the two root counts

Use $n$ copies of $U$ and $n$ copies of $\bar U$ with independent
commuting square-zero variables. At first omit the means. Give each
variable radius $R/(2n)$, $R=u^{5/2}$. At the fine end the total
sum is at most $R$ and the sum at any anchor at most $Ru^{-4}$.
For the remaining increments after each step use $D_s,T_s$ for
these two bounds in the order per anchor, total. Write $V_s$ for
the part of the total of degree at least two. Include the scalar
newly extracted on that step in the estimate, omitting it from
the next input. Then
$$
 \begin{aligned}
    D_s&\le Q R u^{-4} m_s^{6/5},&
    T_s&\le Q R m_s^{-14/5},\\
    V_s&\le Q^3 R^2 u^{-4}m_s^{-8/5}.                              \tag{4}
 \end{aligned}
$$
In using (4) take also $D_s\le T_s$. The maximum of
$\min(u^{-4}m^{6/5},m^{-14/5})$ is at $m=u$.
Consequently the per-anchor cost is at most
$$
                   Q R u^{-14/5}=Q u^{-3/10}.                       \tag{5}
$$
This tends to zero even after any fixed number of single-step
polynomial losses since $u\ge y^\alpha$.

For the first step $p R u^{-4}=p u^{-3/2}$ is eventually below
$1/4$. Sum (3), starting at two for $V_s$. For later steps (5)
permits the nonlinear estimate of §2. On that step
$p_s D_{s+1}$ is eventually at most $L^{-14/5}/4$, so (2)
and this extra term propagate the first two bounds. For the
third bound the linear term is at most one half of the new
envelope since $L^{-14/5}\le L^{-8/5}$. The nonlinear part satisfies
$$
 p_s T_{s+1}D_{s+1}
    \le p_s Q^2 R^2 u^{-4}m_{s+1}^{-8/5}
    \le \tfrac12 Q^3 R^2 u^{-4}m_s^{-8/5}.
$$
This proves (4) for the **sum** of the indicated degrees at once.
The exponent of $m_{s+1}$ uses both bounds at the same level.

Now take any color-enlarged positive paired sublist of $I$.
Insert each pair with a separate even variable of radius
$Q^{-3}/(1+|I|)$, with the three colors summed in the pair.
In (3) use the distinguished total $Q^{-3}$ for these inputs,
absorbing the fixed color and slot costs in $p$. The total cost
of terms carrying any such variable after the first step is
at most $2p Q^{-3}$. At later steps it contracts by at least a
factor two. Indeed if the old total for these terms is $A$, its
next bound is
$$
       \tfrac12 L^{-14/5} A+p_s A (D_{s+1}+A) \le A/2 .
$$
This applies also to pairs at the sites of the stencils. The pure
bounds (4) are unchanged by restriction of the label algebra.

## 4. Restoration, positivity and extraction

All extracted contributions at degree at least two in the pure
variables together cost at most $C Q^3R^2/u^4=C Q^3u$, by (4)
and the scale ratios at least three. The sum of the costs of
extracted terms containing a pair variable is bounded uniformly.
For the linear scalar, multiply by the exponential of the negative
vacuum means with their variables. Its residual total cost at $t$
is at most $C_{t,d}QR m_t^{-14/5}$. In fact the empty reading of
each original singleton divided by $\mathcal Z$ is its vacuum
mean, the empty unmarked reading is one, and the remaining term
has exactly one increment. The sum of its bounds at these radii
is at most $C_{t,d}T_t$. Thus this subtraction works independently
of every paired reading. It uses the original partition function.
Since $m_t=(a_t/a_0)M$ and $u\le M$, the last error tends to zero.

Restore on the remaining fixed lattice at $t$. By Limits §2 the
compensated unmarked factor in vacuum units is bounded there.
For an absolute bound on a coefficient sum at the indicated radii
use Restoration (1) with all the marked increments. Specifically
one projected creation or removal has norm at most one, the regular
exponential is bounded by the exponential of the absolute sum,
and dropping the packing exclusions in this bound costs at most
the exponential of the sum of the packing entries. For the marked
additions these two sums together cost at most $T_t+2p Q^{-3}$.
The complete-line evaluation at $t$ has fixed norm. These estimates
give, before undoing any radius, an absolute coefficient sum at
most $C_{t,d}\exp(C_{t,d}Q^3u)$. No norm of a ket is divided by
its empty coefficient.

Extracting all $2n$ variables produces exactly
$|U-\mathbb E_0 U|^{2n}$. The factorials of the exponential cancel
the permutations of the distinct even variables. Apply Positive
readings (2) on each original history. On a complementary pair
of readings use Cauchy–Schwarz, multiplying **both** integrals
by this same nonnegative moment. Enlarging each pair to its color
sum before integration and summing at most $2^{|I|}$ choices gives
$$
 \mathcal Z^{-1}\int |U-\mathbb E_0U|^{2n}\|T_{I,t}\|\,d\mu
 \le C_{t,d,I}\big((1+|I|)Q^3\big)^{|I|}
        \exp(C_{t,d}Q^3u)\,(2n/R)^{2n}.                            \tag{6}
$$
Use $n=\lfloor\delta R/8\rfloor$ and divide by $\delta^{2n}$.
Then $2n/(\delta R)\le1/4$ and $n\ge\delta R/16$ eventually.
The positive exponent $C_{t,d}Q^3u$ divided by $R$ tends to zero.
This proves (1). Only bounded, evaluated gauge stencils occur in
the increasing list. The number of raw fermion slots is fixed.

## 5. Arbitrary sharp partitions before the gauge integral

Take a family of at most $C M^C$ tests in §1 with
$u\ge\lceil y^{9/20}\rceil$ and a common fixed tolerance. Let
$\mathcal B$ be failure of at least one test. Then the estimate
$$
      \mathcal Z^{-1}\int_{\mathcal B}
                       \|T_{I,t}\|\,d\mu
                   \le C \exp(-c y^{9/8})                            \tag{7}
$$
follows by the union bound, since $\log M=3\pi^2(y-x)/11$.

For clarity (7) applies also to the **absolute sum** over the
heights of Lines and Opposite at the original retained resolution.
Indeed, first take the empty output component of $T_{I,t}$. It
is the actual unnormalized centered coefficient at the prescribed
fine coordinates, independent of auxiliary histories. All further
probability kernels integrate to one. The event $\mathcal B$ depends
only on original links. Hence (7) for this component is an original
microscopic estimate, available beside any other normalized draws
from these same links.

At a fixed draw take any fixed number of centered linear rows
with entries bounded by $C M^C$ and the fixed finite set of output
rows at a fixed physical resolution with the same bound. They can
depend measurably on the whole draw. The rows of $B,T,F$ of Lines
satisfy this bound by their stated norms. For a row with an arbitrary
orthogonal projection on the right use its unprojected Euclidean
norm as an entry bound. Expand each output coefficient in ordered
fine coordinates, keeping all slots in a single centered word. Each
term multiplies the preceding microscopic coefficient by at most
$C M^C$ with changed constants, since the number of rows is fixed.
There are at most $12(d/a)^4$ choices per coordinate and at most
that many distinct heights per filtered row. Taking the Hilbert norm
by the sum of absolute values costs only the fixed number of output
subsets. The same proof covers a fixed number of ordinary ordering
corrections, each a bounded contact matrix on fine coordinates.
Thus in the brackets and with the opposite pair $Z_{cd}(f,w)$
of Opposite §1, $c,d$ here denoting heights,
$$
 \boxed{\displaystyle
  \left[\mathbf1_{\mathcal B}
   \sum_{\substack{c,d\ge0\\\mathrm{distinct\ heights\ per\ row}}}
                  \|Z_{cd}(f,w)\|\right]\le C \exp(-c' y^{9/8}).}    \tag{8}
$$
Equal heights are included. The sum uses the two indices
independently. This holds for $B,B$ and $T,T$ separately, on
compulsory kernel strata as well, with no inverse singular value.
Arbitrary partitions and bounded adaptive multipliers follow by
the triangle inequality. In particular restricting the heights
to the original physical window does not change (8). The bound
also holds for the difference. Its use requires the actual common
bare law of the two integrations as in
[Common (1)–(3)](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923**.

Similarly use Several §2 for any fixed list of its Ward insertions.
First truncate there at $\lceil y^2\rceil$ blocks and at face
logarithm $-y^2$. Their absolute expansion uses boundedly many
letters with position sums and total coefficient costs bounded by
$C M^C$. The discarded terms have the absolute estimate
$C e^{-c y^2}$ of that section, still valid on $\mathcal B$ by
dropping this additional indicator. Thus (7) holds on this list.
This use only discards a rare event. Replacing small fluctuations
by the mean in a signed Ward reading requires a further estimate,
as in [the centered comparison](overlap_conditioned_stencils_dec29.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
