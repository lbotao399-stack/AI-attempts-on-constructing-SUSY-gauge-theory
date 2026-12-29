# Arbitrarily many height labels in a fixed ordered word

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6ddcdc68e20c63e2008bd77066dd2c03883ca6ce).
[Separated measurements, proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229)
is the additional source input from [PR 1485](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1485).

## 1. One free row and spatial bounds on the others

Use [Selection §1](selection.md) and the [weighted trace](hierarchy.md)
including the signed division, all original hypotheses and
constants. At a draw normalize each ordinary row $w$ by
$v=w/\sqrt q$. Spectral tests may be any families of whole
height projectors $E_c$ of the original overlap, with a
different family in each slot. Let $V$ be the span of the
actual rows $v E_c$ in its selected family. A spatial price
at exponent $p$ is a bound
$$
     \sum_j d'(y,y_j)^{-p}|l_j|^2\le A\|l\|^2
        \quad\text{for all sites }y,\ l\in V,                     \tag{1}
$$
where $d'$ is the clipped physical distance of Hierarchy,
$j$ includes site, color and spin, and the norm on the right
is the counting norm. This can be checked on any larger space.
One sufficient condition at fixed $p$ is the bound
$\|\mathbf1_{B(y,t)}l\|^2\le C t^{p+\delta}\|l\|^2$ for
$a\le t\le1$ with $\delta>0$. Sum dyadically, including the
smallest ball. At $\delta=0$ one loses $O(1+N)$, allowed
for the rapid comparison.

Consider the ordered centered variation
$$
   \mathcal D(I)=\sum_{c(1),\ldots,c(m)}
      \|\mathcal W_s(I,w_1 E_{c(1)},\ldots,w_m E_{c(m)})\| ,
$$
where $I$ is empty or a single **unprojected** coordinate $f$
of $F=B-T$. The norm includes all subsets of the original
remaining $B$. Fix $m$ and any measurable event $\mathcal A$.
Choose any one of the $m$ rows as first. Assume (1) with
constant $A_i$ on the indicated spans for $2\le i\le m$.
There is no spatial condition on the first row. Then pointwise
$$
 \boxed{\quad
   \mathcal D(I)\le C_{s,m}\Phi_{m,p}(I)
        \prod_i\|v_i\|
        \prod_{i=2}^m ((i-1)A_i)^{1/2} .\quad}                    \tag{2}
$$
Use empty products at $m=0$. In particular, for $p=2$,
if the norms and the required spatial prices on $\mathcal A$
are at most $C_*$, then by Hierarchy (6)
$$
 [\mathbf1_{\mathcal A}\mathcal D(f)]\le C_* L^{-u/8},\qquad
 [\mathbf1_{\mathcal A}\mathcal D(\varnothing)]\le C_* .          \tag{3}
$$
By [Endpoint (1)](endpoint.md), for every $p\ge2$ the second
bracket is **uniform in the cutoff on this plateau** if these norm and spatial bounds are uniform. With
actual comparison rows $T$, the corresponding norm factor for
$m$ such rows is at most $C x^{m/(8J)}$ by
[Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md).
That factor can grow.

To prove (2), fix a scalar output coefficient. Choose phases
$\theta_{\mathbf c}$ attaining its absolute sum and form
$$
       K=\sum_{\mathbf c}\theta_{\mathbf c}
            \bigotimes_{i=1}^m v_i E_{c(i)} .
$$
By orthogonality $\|K\|^2\le\prod_i\|v_i\|^2$, regardless
of the number of height tuples. For fixed coordinates other
than $j_m$, the last-coordinate slice of $K$ belongs to
$V_m$. The factor $d_m^{-p}$ of $\omega^{-p}$ is the largest
of the $m-1$ inverse powers of distances to previous sites.
Bound it by their sum and apply (1) on that slice. This
replaces the last weight by $(m-1)A_m$. Repeat backwards,
keeping every other coordinate fixed in the current slice.
No assumption on the pointwise norm after a partial contraction
is necessary, because the earlier weights are independent of
all later coordinates. Thus
$$
        \sum_{\mathbf j}\omega^{-p}|K_{\mathbf j}|^2
            \le \prod_{i=2}^m ((i-1)A_i)\prod_i\|v_i\|^2 .
$$
Cauchy with the weighted coordinate sum in $\Phi$ gives the
claim for the scalar coefficient. Sum over the fixed number
of output coefficients at $s$. This also explains why (1)
is imposed on the span, not just separately on its basis
vectors. A joint bound on the weighted tensor norm for the
actual family of phases suffices in place of the product test.

## 2. A projected discrepancy and arbitrary high slots

Take $b>0$ with $q/b\le C_*$. Fix any number $m$ of actual
other chiral rows $w_i$ with $\|w_i\|\le\sqrt q C_*$,
possibly depending on the draw. Require (1) at $p=2$ with
cost $C_*$ **only on the low spans**
$$
             V_i^{<}=\operatorname{span}\{w_iE_c:0\le c<b\}.
$$
Use every $i$ here. The selected row $f$ requires no spatial
bound. Neither do the unmodified output rows in
$\mathcal W_s$, the high spans or any particular choice of
eigenbasis. On $\mathcal A$ suppose these bounds hold. Then
$$
 \boxed{
 \left[\mathbf1_{\mathcal A}
       \sum_{c,d_1,\ldots,d_m\ge0}
       \|\mathcal W_s(fE_c,w_1E_{d_1},\ldots,w_mE_{d_m})\|
 \right]\le\epsilon_N .}                                           \tag{4}
$$
The intermediate bounds below are at most $C_* L^{-u/8}$.
There is no hypothesis on the total low rank, on spacings
or on the dimension of the kernel. In particular for two
opposite rows it suffices that the **other** projected low
span obey (1) with cost $C_*$. When several slots change
from $B$ to $T$ use (4) in a telescope, checking the required
low spans for the remaining external slots at each step.

### 2.1. Low spectator rows

First take $d_i<b$ for every spectator and sum $c$ freely.
We work on one ordered output coefficient at a time.
For $c>0$, use the original conservation identity
[Signed (1)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md)
on the word with $f$ uncut and all $w_iE_{d_i}$ fixed.
For completeness expand all uncut slots into heights.
A nonzero term has an equal number of plus and minus slots
at each **positive** height, by the mixed positive form and
the compulsory kernel top. Multiply by this difference at
$c$ and sum, preserving the order of the word. Thus we can
solve for the term with $fE_c$ by moving the projector to
one of the other slots, always leaving $f$ uncut.

* On an already projected spectator the new factor is
  $\mathbf1_{c=d_i}$. In the sum over $c>0$ this costs at
  most the uncut-$f$ estimate (3).
* On one of the unprojected output rows the new factor is
  the actual $B_j E_c$. Use this row as the **free first
  row** in (2) and use the fixed low spans for the others.
  This estimates the coefficient with that output row removed
  from the remaining list. Exterior permutations cost only
  signs. The norm of $B_j/\sqrt q$ is at most polynomial.

There are only finitely many rows at the fixed resolution.
Finally recover $c=0$ by the uncut word minus all positive
terms. This proves (4) in the low spectator case, including
singular rank. The kernel was never assigned a signed charge
balance of its own.

### 2.2. Removing high spectators without a spatial assumption

Split spectator heights at $b$. First suppose exactly one
spectator has height $d\ge b$, with row $wE_d$. Write $J$
for all the other, low, spectator arguments. For clarity put
$$
 A_d(v,w)=v E_d X w^T,\qquad
 C_d(w)=wE_d X B_{\rm opp}^T ,
$$
using the appropriate chiral block with its order sign, and
zero for an impossible pairing. The operator norm of the
high mixed block of $X$ is at most $1/b$. Orthogonality gives
$$
   \sum_{d\ge b} |A_d(v,w)|\le \|v\|\,\|w\|/b,\qquad
   \sum_{d\ge b}\|C_d(w)\|\le \|w\|\,\|B_{\rm opp}\|_{\rm HS}/b .
                                                                    \tag{5}
$$
Thus these costs for allowed rows are at most $C_*$.

The high argument cannot attach to the kernel or any low
spectator. By [Edges (2)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
on the whole array, it pairs with $f$ or supplies a retained
one-form, whose exterior multiplication costs at most its
Euclidean norm. In particular **solve for the direct term**
using the unprojected $f$.
$$
 |A_d(f,w)|\,\|\mathcal W_s(J)\|
   \le\|\mathcal W_s(f,w E_d,J)\|
                +\|C_d(w)\|\,\|\mathcal W_s(f,J)\|.               \tag{6}
$$
A fixed permutation of the slots changes only signs. Summing
over the allowed $J,d$ and integrating, the first term has
(3) with $w$ as free first row. The second has (3) and (5).
With $f E_c$ instead the direct term requires $c=d$,
so (6) pays exactly its absolute sum over the two independent
heights. The remaining product with $\|C_d(w)\|$ is paid by
§2.1 and (5). In particular this reasoning never asks for a
moment of a product of two independent gauge expectations.

For more high spectators expand the first one in the same
way. Its retained one-form is paid by (5) and induction on
the remaining high count. A pairing with another high spectator
forces equality and costs (5) times the smaller problem with
both deleted. The last possibility is a direct pairing with
$f E_c$. It leaves a word on the other spectators, without
$f$. To justify using (6) here, expand **all remaining high
spectators in that latter word**. They can pair only with
each other or the retained output. Their absolute sum is
bounded by $C_*\|\mathcal W_s(J)\|$ for the low roster $J$,
by successive applications of (5) and the one-form bound.
Now (6) applies, with exactly that roster. Inducting over
the fixed number of external slots proves (4).

The same high expansion, without a discrepancy anywhere,
gives the unmarked estimate (3) on the whole spectrum under
(1) at low heights, allowing one arbitrary low span. Its
constant includes the costs in (5). If one wants a bound
uniform in $N$ for unmarked rows without controlling the
retained factors in (5), one can use (2) directly on the
whole spans or work with a fixed scalar word with **all**
its slots displayed. In the latter case on the high block
there are only pairings among the displayed rows and no
retained factor in (5). At $p\ge2$, with $q/b$, the normalized
row norms and the indicated low prices uniformly bounded,
the full ordered scalar variation is then uniformly bounded
at the fixed stage. This includes nonzero saturation on a
singular configuration.

### 2.3. Unit contacts

For an originally bare scalar word expand off the unit contacts
as in [Frames §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/frames.md). Each contact
uses the same height on both sides, and its absolute sum costs
at most $q C_*$ in these units. The zero-height contact wedges
to zero against the compulsory kernel top. If the discrepancy
is still present after contacts, apply (4). If it was used
in a contact, apply the unmarked bound just proved to the
remaining centered word. The factor $q$ is rapid even after
the stated costs. The same conclusion holds coefficientwise
with other unprojected retained rows. More explicitly, a
contact with such a row removes that output index. What
remains is one coefficient of the same centered array on
the other indices, and there are fixedly many choices.
Contacts only between retained rows cost at most their
norm product. This proves the stated comparison with the
original unit contact and no divergent multiplier added.

## 3. The scope of the two spatial tests

The result here only probes the low subspaces generated by
the actual spectator rows. It permits very many heights,
and deterioration of (1) by factors $P_NY^C$ still gives (4).
For example a uniform counting-to-physical bound
$a^{-1}(\sum_j |l_j|^4)^{1/4}\le C_*\|l\|$ on each indicated
low span implies the ball estimate at the endpoint, by the
site count in [Opposite §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/opposite.md).
It is not necessary to test every linear combination in the
entire low spectral space for this result. Conversely the
[measurement argument](selection.md) permits large spatial
peaks of some individual rows with no bound like (1), as
long as sufficient mass persists outside the small union
of balls. The two conclusions can be applied on a measurable
union by positive upper bounds.

These estimates concern independent **row** masks, including
their coarsenings and arbitrary bounded joint tests after the
sum. Products of prescribed Wick matchings and prescriptions
with independently large renormalization factors are different
questions. The comparison can leave a nonzero low word.
There is no proof here of the remaining spatial coverage,
the unconditional physical low tail, or a spectral mass gap.

Signed by OpenAI Codex GPT-6 under Li Botao.
