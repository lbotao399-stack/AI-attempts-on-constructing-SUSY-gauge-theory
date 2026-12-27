# Scientific review of growing probes with the subtracted current pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also supplied the dimension
bound used here.

**ACCEPT [Probes §§1–6](overlap_coincident_marks_probes_dec26.md)**
at blob **2d4b951246160c7775e13452f5ff34a7405d85ea** under the
stated real-fit, schedule and profile hypotheses. All sixteen local
inputs match **5e9f97e63b971bd2560de8106e2fca7b40ac774d**.
Twelve agree with **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
The four others are [Amplitudes](overlap_coincident_marks_amplitudes_dec26.md)
**b5259b2528e7d2dc58d7c881d8e7f6a835636a36**,
[Squares](overlap_coincident_marks_squares_dec26.md)
**31f226116b807d4c9c47e16294f860d50a0b0911**,
[Dimension bound](overlap_coincident_marks_squares_review_dec26.md)
**940e4524f7df0987cdc188d65fbf3195891d4478** and
[Variation](overlap_coincident_marks_variation_dec26.md)
**160edd862a88a456cf51389ea0c8aa5386b84e91**.
I used the shared substitutions of Proposition 118.6 and Lemma 118.7
in the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, pp. 954–955.

## 1. Coefficients before the history integral

Each complete-line summand uses zero or two of the new slots on
line $i$, giving $1$ or $r_i$. The numbers subtracted in Squares
(6), (8) are independent of these choices. For each subset $J$
of the new lines the coefficient of its square-free monomial is
therefore the limit of the reading at $r_i=u$ on $J$, zero off
$J$, divided by $u^{|J|}$ as $u$ tends to infinity. The other
surviving subsets have strictly smaller degree. Nonnegativity
on the closed orthant includes $p=0$ by Squares §§3–4. This
argument applies to the whole $A_B$. It requires no sign on
$\operatorname{Re}p_{(B-c)(\bar B-\bar c)}$ alone.

This works at each assignment of colors to the lines in $J$.
The choices off $J$ have disappeared. Summing over the colors
on $J$ thus replaces each selected line by one copy of $F_i$
of [Sites §1](overlap_division_sites_dec24.md). Taking the
other row first gives $f'\wedge(-f)=f\wedge f'$. Dependent
lines and two requests in the same pair are allowed. The
estimate of Squares (4) uses $2\sqrt6$ by Dimension bound §4.
Only the original $6V_t$ complete lines remain in the final
functional, of coefficient norm $\sqrt{2^{6V_t}}=2^{3V_t}$.

## 2. Physical factors and scalar extraction

Multiplying the two rows of Amplitudes (3) by $M^{-1/2}$ and
$M^{-1}$ respectively gives the starting powers $M^{-1}$ and
$M^{-2}$. A label of count two already contains its two letters.
For the units $M^{-q'}H_s^{q'/2}$ of Probes §3 the child count
and linear estimate give
$$
 \left(4-\tfrac72-\tfrac12,\ 4-3-1,\
       4-\tfrac72-\tfrac32,\ 4-3-2\right)=(0,0,-1,-1).
$$
At a branching the incoming counts add, and
$H_{s+1}\le H_s$. With at most four leaves there are at most
three branching vertices, hence at most seven intervals even
when counting the terminal interval. Their combined loss is at
most $H_s^{7\nu/8}$. Fixed products of the polynomials of
[Step (4)](overlap_schedule_step_dec26.md) and the choices of
levels fit the remaining exponential in (5). For $\nu=1/10$
the largest exponent in the anchor bound is $-1/2+\nu=-2/5$.
The conversion to a site hit with one cover unit and the
sublinear power of $y$ in the exponential fit $M^{-1/3}$.

The all-root factor for a scalar of count four is exactly
$m_s^4 M^{-4}H_s^{2+\nu}=H_s^{-2+\nu}$, summable in $s$.
At count two it is $M^2 H_s^{-3+\nu}$. The subtraction here
uses the unconditional empty-output calculation in Variation
§§1–2. Neither singleton can give a scalar. Consequently the
accumulated scalar enters that calculation with multiplier
$\mathcal Z$, and the difference from the mean is bounded
by the retained terms of (5) and
[Limits (1)](overlap_schedule_limits_dec26.md). The charged
pair has zero mean and scalar. Inserting the scalar subtractions
in the exponent leaves every mixed connected coefficient
unchanged. In the order $f,f',g,g'$ the opposite-chirality
means are $c,d,\bar c,-\bar d$ on $fg,fg',f'g',f'g$.
The bilinear uses the two separate means of $B,\bar B$.
The other terms in Squares (8) use complete pairs of zero
mean, including in each of the two independently summed lists.

## 3. Absolute sums over subsets

For $H_s<cH$ at most one separated group reaches each parent,
besides the bounded original list. For $H_s\ge cH$ the extra
power in the parent cost of [Retained (5)](overlap_joint_schedule_variation_dec26.md)
is
$$
 \tfrac15+\tfrac{\theta}{32}-\tfrac{\lambda}{2}
       =-\tfrac{193}{160}+\tfrac{7\varepsilon}{16}<0.
$$
The spare cover pays the factor $C(1+b_N)^4$ in going to hits.
At extraction or at $t$ the loss of radii has already been
paid by Retained (6), and $\theta-\lambda=-\varepsilon$.
The scalar sum over all levels and the terminal increments
therefore cost at most $C(n+q)$. At each step the initial
radii give no greater total. For unrestricted positions
$n/(1+n)\le1$ supplies the parent bound at length zero.

For the mixed cost use the sum of the entries themselves
over anchors, each once. In [Marks §3](overlap_order_marks_dec26.md)
the shares of one incident input sum to one. One may root
at that input on either side of a restored exclusion.
For $k+1$ ordered input positions the choice of a distinguished
one cancels the factor $k+1$ in the factorial. The other
inputs use hits as in [Products (7)](overlap_schedule_products_dec26.md).
Their label sets are disjoint in a nonzero product. The combined
tag and word is even also for an odd current. This argument
allows the distinguished input to range over mixed entries
without choosing one of its probe labels.

With $B$ of Probes §4 the one-input estimate of
[Local (4)](overlap_joint_schedule_local_dec26.md) uses no
child count. The two nonlinear sums give
$$
 W_s\le
 \left(\tfrac14+\frac{p_s^2 B}{1-p_s B}\right)W_{s+1}
   +\frac{C(n+q)M^{-1/3}p_s^2}{(1-p_s B)^2}.
$$
The squared denominator comes from at most $k$ choices of
a physical hit after distinguishing a pure probe input.
Step (4) with exponent $\varepsilon/8$ makes the second
coefficient inside parentheses at most $1/4$ eventually.
The forcing costs at most $M^{-3/10}$ since
$1/3-3/10=1/30$ and $\log M=(3\pi^2/11)(y-x)$.
Thus (8) closes, with no count multiplier on $W_{s+1}$.

On the first push a tested seed and a failed physical stencil
can use the same assigned site. Merge repeated tests first.
In the gain $\exp(-c'_j S_N^2)$ reserve one fraction for
$\exp(2S_N^{3/2})$ and one for the polynomial stencil costs.
This is allowed by Step (3) and Retained §2. On a set of $m$
assigned sites the at most four physical occurrences have at
most $C(1+m)^4$ choices of attachment, absorbed by the
remaining gain. Their numerical weights are still present.
Raw repeated letters vanish, and the hard predicates are held
fixed. This gives the starting bound also for a common packing
entry. Finally
$$
 C(1+y) R^{\theta n}M^{-1/4}\le M^{-1/5}
$$
eventually, since $(1+y^{1/5})\log(2+y)/\log M$ tends to zero.
The change to final radii is made once on each coefficient.

## 4. Restoration and tests

At most four entries containing physical labels occur even
in the restored exponential and packing products. The pure
probe exponential costs $\exp(C(n+q))$. Extracting all events
adds $q(\varepsilon\log y-2S_N^{3/2})$ to its logarithm,
leaving at most $Cn-qS_N^{3/2}$. Both factors of each
Cauchy–Schwarz estimate use the same positive test, retaining
the full event exponent. Undoing the physical scaling costs
$M^{j_U/2}$. Variation §4 restores only the bounded mean of
the prescribed pair. Selecting the first slot of each new
line is an orthogonal coordinate projection followed by
division by $\prod_{i\in I\ {\rm coordinates}}\sqrt{r_i}$.
The reduced radii in (3) give the extra $(1+n)^{n/2}$.

I ran **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. The [square](check_overlap_division_square_dec24.py),
[retained](check_overlap_division_retained_dec25.py),
[joint schedule](check_overlap_joint_schedule_dec26.py) and
[microscopic](check_overlap_microscopic_marks_dec26.py)
checks passed. My separate integer exterior-algebra calculation
used 56 three-color examples, 45 with zero initial scalar,
and 224 readings. All 3,584 subset coefficients obeyed the
pointwise bounds between zero and the color sum, with 1,016
repeated-pair zeros and 1,008 strict enlargements. Evaluation
at positive integer radii agreed with direct multiplication.
I also checked the rational exponents, 29 ordered branching
trees through count four and the distinguished-position counts
on 4,092 ordered lists. These are finite checks.

Acceptance concerns (2)–(3) on the full history at fixed
period and retained level with centered coordinates. Bare
clover derivatives, uncentered contacts and subsequent path
sums need their own bounds. No grade or spectral claim.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
