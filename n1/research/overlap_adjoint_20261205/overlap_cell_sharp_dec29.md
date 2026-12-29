# Unweighted variation for independently cut low rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input a2f5e495](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

Keep [Cell means §§1–4](overlap_cell_inverse_dec29.md) and
[Moments §§1–4](overlap_cell_moments_dec29.md), including the
assumptions of [November §§7–16 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Use the coefficients of [Edges §1](overlap_window_edges_dec28.md)
and the assignments of [Cuts §§1–3](overlap_window_contacts_dec28.md)
on the original microscopic matrix. All physical hypotheses,
including those of [Hierarchy §§1–5](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md),
are retained. Write $a=a_N$ and $M=M_N$ as in Moments (1).
The following is an alternative source comparison for
[the test in §C](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md).
It uses $T_M$ on the whole physical low interval, including zero.
The earlier sampled row of Interval is used only in the uncut
estimate in Moments (3).

## 1. Estimate without spatial restrictions

Use any fixed number $m$ of chiral ordinary slots of Moments §1.
Write $I$ for any subset of their positions. In each $i\in I$
choose an independent height $c_i$ of the microscopic operator.
The list with rows $w_i E_{c_i}$ at those positions and $w_i$
elsewhere is in its original order. The coefficient $\mathcal W_s$
includes the remaining unmodified output as in Moments. Replace
any nonempty subset of the projected rows by $T_M(w_i)E_{c_i}$,
restricting the heights of the **changed** rows to $[0,1/(8M)]$.
Write $\Delta\mathcal W_s$ for the difference at this very tuple.
All other projected heights may be arbitrary. For every $A>0$,
$$
 \boxed{\displaystyle
   \left[
    \sum_{\substack{(c_i)_{i\in I}\\\mathrm{allowed\ height\ tuples}}}
                         \|\Delta\mathcal W_s\|
   \right]\le C_A a^A .}                                           \tag{1}
$$
The same conclusion holds when some of the unmodified positions
already use $T_M$ or the other rows of §3. In particular this proves
the estimate for *two opposite chiralities* on independent low
positions, on the whole output. At fixed $b>0$ the entire prescribed
physical interval $0\le c\le ab$ belongs to $[0,1/(8M)]$ eventually,
by Moments (1). The same choice works for every $b$ in an exhausting
increasing sequence of compact threshold sets.

The sum is over distinct heights separately in each position.
It keeps repeated values in different positions and does not
separate a tie. All sums and norms precede the original gauge
integral with its single divisor. One can take arbitrary joint
multipliers of modulus at most one, chosen on the draw.
There is no low-rank, level-spacing or spatial concentration test.

## 2. Proof

Only a fixed power loss in $1/a$ is needed on *unmarked* microscopic
coordinate tensors. For $m$ fixed, [Hierarchy (6)](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md)
at exponent two gives, for $q=a/\beta_N$ as in that estimate,
$$
 \left[
  \left(q^m\!\!\!
     \sum_{\substack{j_1,\ldots,j_m\\\mathrm{fine\ coordinates}}}
    \|\mathcal W_s(e_{j_1},\ldots,e_{j_m})\|^2\right)^{1/2}\right]
        \le P_N a^{-\max(0,m-1)} .                                \tag{2}
$$
Indeed the first distance is one and each of the other clipped
physical distances to earlier arguments is at least $a$. Each
$e_j$ here is a coordinate row of the indicated chirality.
Sum finitely many choices of chiralities if needed. For the
empty list use $[P]\le C$. Repeated sites were included in
Hierarchy. We need only its unmarked estimate, so its special
choice of discrepancy does not enter the proof.

Telescope the changes of rows. In one term there is a factor
$(w_i-T_M(w_i))E_{c_i}$ with its actual height. By Cell means (6)
its counting norm is bounded by $101\,4^{-r}\sqrt a P_N$,
$r=(1+N)^2$. Every other row costs at most $\sqrt a P_N$.
At each tuple expand multilinearly on the *full* coordinate
tensor in (2) and take Cauchy–Schwarz. These are rows in
a tensor product of separate coordinate spaces. The Hilbert
norm of the product is the product of their norms. Hence after
integration a single term costs at most
$$
             4^{-r}P_N (a/q)^{m/2} a^{-\max(0,m-1)} .
$$
Each position has at most $12(d/a)^4+1$ distinct heights.
This last deterministic count is harmless even after multiplication
over all the positions. In fact $a/q=\beta_N\le P_N$ and
$\log(1/a)=O(1+N)$ on [Interval (1)](overlap_window_interval_dec28.md).
For every fixed $A,m$,
$$
           4^{-r}P_N a^{-5m-A}\longrightarrow 0 .
$$
This proves (1). In particular the estimate does not convert
an integrated signed error into a pre-integration absolute one.
It applies Cauchy–Schwarz on each draw, then uses the integrated
positive norm (2). No product of individual propagating Wick
entries has been estimated at a small height.

For disjoint cells of any partition use multilinearity on each
cell product. Each height tuple occurs in at most one such product.
The triangle inequality therefore bounds the variation on cells
by (1). Endpoint conventions, including a cell containing just
the kernel, do not affect the proof.

## 3. One comparison for arbitrary mixtures of low, high and uncut arguments

For clarity there is also a single assignment covering changes
on **every slot**, including those not required to be low.
It uses the same $T_M$ of (1) on the bottom interval, a second
transported-cell reading and a polynomial in the high part.
Fix these three assignments once, before any physical threshold,
partition or observation is supplied. For each row $w$ use
the following row at height $c$, followed by $E_c$ in all cases.
$$
\begin{array}{c|l}
  \mathrm{height} & \mathrm{comparison\ row}\\ \hline
  0\le c\le1/(8M) & T_M(w)\\
  1/(8M)<c\le1/512 & T_{64}(w)\\
  1/512<c\le1 & w\big(1-(1-D^\dagger D)^{2^{20}r}\big)
\end{array}                                                         \tag{3}
$$
Use $M>64$. To read an uncut position sum the three rows
after their respective interval projections. This gives a
single linear source map on a history. Its subsequent projection
on *any* requested cell gives exactly (3) summed on that cell.
Thus neither the assignment nor its transition values depend
on the requested cells. The two lower intervals both use only
the cell means for the fermion measurement. In particular
there is no follow-up fine-row correction inside the physical
low interval. There the comparison in (1) already suffices
with original spectators.

On the highest interval the extra factor is the finite geometric
sum for the inverse when one such endpoint is contracted.
Indeed, with $K$ as in Cell means,
$$
 \big(1-(1-D^\dagger D)^{2^{20}r}\big)K
   =\sum_{\substack{0\le j<2^{20}r\\\mathrm{geometric\ series}}}
            (1-D^\dagger D)^j (D^\dagger-D^\dagger D).              \tag{4}
$$
This holds also on the kernel. The expression requires no
massless inversion. If both ends use this row include the
second polynomial on the other end. Its defect in row norm
on the indicated interval is at most
$(1-2^{-18})^{2^{20}r}\|w\|\le e^{-4r}\|w\|$.
The middle defect is bounded by $101\,4^{-r}\|w\|$ by
Cell means (6) with $M=64$. All three rows cost at most
$101\|w\|$.

Consequently (1) holds also for substitution of (3) on
**any subset** with the height tuples now unrestricted,
including all atoms at once. Simply expand any uncut
position in heights, use the appropriate estimate at that
height and apply §2. The proof works for the finite extra
read stencils of Cell means §4 as well. Their additional
error is smaller than every fixed power of $a$, so it
absorbs the fixed powers in (2) and the height count.
For (4) the same polynomial comparison of Cell means §4
applies, or telescope the powers directly. The projections
specifying which heights are read are always the true ones.

## 4. Why this is a source comparison

The single bottom row $T_M$ has an uncut estimate independent
of the approximation by cells on sharp positions. By Moments
(2), (7)–(8) it has vanishing row strength in the units
$\sqrt a$ in all fixed moments against $P$, preserves compulsory
columns and gives the same uncut limits. It gives a direct
absolute high estimate against the original complementary
coefficient. In particular using $T_M$ on all slots in
the grouped physical low experiment has the original limit
by expansion of the high complement as in Cuts. The latter
argument uses only (7) for the *uncut* complement. Its error
is rapid in $N$. If other positions have independent sharp
low masks, one instead uses (1) with the other positions
unchanged or the full assignment (3). Multiplying a rapid
bound in $N$ by a power of $1/a$ would be invalid.

For (3) itself the direct high estimate also follows from
Moments (8) on its bottom interval. In the other two
intervals the positive propagator has norm at most $8M$,
so an absolutely summed pairing costs at most $aM P_N$
by orthogonal Cauchy–Schwarz. Each interval can be summed
separately. This part is rapid pointwise. Thus (3) retains
the high estimate without a small strength claim on its
whole unfiltered row. Equivalently its error from the
actual uncut coefficient is already controlled by (1)
on the full spectrum.

[Physical tests](overlap_cell_physical_dec29.md) applies these
bounds to the specified contact operations and delayed hierarchy.
Nothing in (1) bounds the unweighted variation of the surviving
common low word separately, and there is no estimate here
for replacing one independently cut *sampled* row of Interval
by another on all histories. The conclusion is for the
transported-cell comparison on the original law.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
