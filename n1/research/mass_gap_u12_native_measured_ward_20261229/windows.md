# Signed windows at arbitrary fixed degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Contact rules](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md) · [Physical comparison](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)

## One coefficient

Let $\omega$ be a scalar reading and let $F_\ell=\omega(P_{T,b}(\ell)x)$
in the [operator convention](contacts.md). For a matrix of high entries
$h$ write $F_\ell[h]$ for the same expression with $b-h$ in place of
$b$. No other argument is changed. If a Gaussian representation is
available, suppose $L_i$ has the same reading as $T_i$ on every input,
$L_i x=0$ and $\{L_i,T_j\}=d_{ij}$. Then
$$
 F_\ell=\omega(x)\,\operatorname{pairs}(d+b,\ell).
$$
Here `pairs` is the signed pairing sum with coefficient one on the empty
list. Moving $L_i$ across the tail gives the signed $d$-hits, and (1)
of [Contacts](contacts.md) adds the $b$-hits. Induction on the remaining
length proves the claim including the factor on the empty input.
[WindowWick](WindowWick.lean) also proves the change $d+b\mapsto d+b-h$.
A physical application using the positive mass law must put the vacuum
in the weight or in the reading exactly once.

## Joint variation before integration

All sums here are finite at a draw. A line uses one independent summation
variable ranging over **whole** heights. The indices can be copied to
both ends, and sums can subsequently be sent to any assignment of cells.
For the two tables $x_j,y_j$ on line $j$ suppose their individual
absolute sums are bounded by $M$ and their difference has absolute
sum at most $e$. For $r$ lines write
$$
 R_r(M)=rM^{\max(r-1,0)}.
$$
Then
$$
 \sum_{\mathbf c}\left|\prod_j x_j(c_j)-\prod_j y_j(c_j)\right|
       \le R_r(M)e.                                                     \tag{1}
$$
[WindowTelescope](WindowTelescope.lean) uses a set of changed positions.
Adding one position replaces just its factor by a difference. The sum
of the absolute tensor factors into the single-line sums by finite
distributivity. [WindowVariation](WindowVariation.lean) inducts over
the set. This includes $r=0$, when the two tensors agree exactly.

A multiplier bounded by $L$ may depend on the entire tuple and
on the draw. The same multiplier must be used on both sides for
this estimate. For at most $P$ matchings, summing into arbitrary
cells and then taking absolute values costs at most $P L R_r(M)e$.
Indeed the triangle inequality on each fiber charges a tuple at most
once, after which the triangle inequality over matchings gives
the stated bound. [WindowCells](WindowCells.lean) and
[WindowJoined](WindowJoined.lean) prove this even when only a
selection of output cells is kept. If the resulting nonnegative sum
is measurable and $e$ is integrable, it is integrable, and the bound
on its integral uses $P L R_r(M)\int e$ with draw-independent $P,L,M$.
The integral is **outside** the absolute sum. The result controls
the comparison difference. Absolute sums over all low heights of an
uncut coefficient may be much larger.

## Heights and masks

In [WindowSlice](WindowSlice.lean) the elementary hypotheses are
$d_c|z_c|\le X_cY_c$, $d_c\ge m>0$, $\sum X_c^2\le U^2$ and
$\sum Y_c^2\le V^2$ with nonnegative $U,V$. For $a,b>0$ and
$ab|w_c|\le d_c$, Cauchy–Schwarz yields
$$
 \sum_c|w_c|\,|z_c|\le UV/(ab),\qquad \sum_c|z_c|\le UV/m.             \tag{2}
$$
For the raw marked unit term, if also $d_c\le1$ and the unit term
has modulus at most $X_cY_c$, the budget doubles for an ordinary
prefactor of modulus at most $1-m$. An unmarked unit term stays
in the contact. Do not include it a second time. The two-end
inequality in [WindowDraw](WindowDraw.lean) first changes one end,
then the other, with the same mask.

## Keeping the uncut complement

On a draw let $h$ be the masked high sums and $q$ their comparison.
For each pair of positions require absolute line sums for the actual
and comparison high choices bounded by $M\ge1$ and $0\le\delta\le1$,
respectively, and the sum of absolute weighted differences at most $e$.
Two budgets apply to the *same* uncut sublists,
$|F_k|\le K$ and $|F_k|\le W$ for $k\subseteq\ell$.
Only $W$ needs an ordinary uniform bound on its integral. $K$ can be
expensive, but must hold pointwise and be independent of the draw.

Write $D=|\ell|$, $p_D(M)=D!(1+M)^D$,
$A=2^D p_D(M)K$ and $B=2^D p_D(1)\delta$.
Then the draw estimate is
$$
 |F_\ell[h]-F_\ell|\le A e+B W.                                        \tag{3}
$$
[WindowScalar](WindowScalar.lean) factors the subtraction as the
pair phase on $-h$ shuffled with the **entire** uncut input. It also
proves the identical formulas for an arbitrary remaining vector.
[WindowPrice](WindowPrice.lean) proves the bounds $p_D(M)$ and
$p_D(M)e$ on the pairing and its change by simultaneous induction.
There are at most $2^D$ assignments. For $h\to q$ pay the $K$
budget on every untouched sublist. For $q\to0$ pay $W$ and use
the small single-line cost. [WindowShuffle](WindowShuffle.lean)
and [WindowIntegral](WindowIntegral.lean) give the pointwise and
integrated conclusions of (3).

Now require $r$ designated high pairs and use the ordered complementary
list as $\ell$. Sum the absolute marked products times the grouped
remaining coefficient $F_\ell[h]$. It is bounded by
$$
 \big(R_r(M)(A M+K)+\delta^r A\big)e+\delta^r(B+1)W.                    \tag{4}
$$
Indeed, comparing just the designated products uses (1) times
the crude bound $|F_\ell[h]|\le AM+K$, obtained by a direct
$h\to0$ comparison. The product of the comparison sums costs
$\delta^r$. Its remaining coefficient uses (3) and
$|F_\ell|\le W$. This proves (4) with no large $K$ multiplying
the ordinary $W$ term. [WindowProduct](WindowProduct.lean) and
[WindowGrouped](WindowGrouped.lean) formalize this argument.
The marked positions are supplied separately from the remaining
list. One must remove both ends before forming that list.
The estimates hold for any such arguments and do not by themselves
check disjointness of an external program's assignment.

Both (3) and (4) prove integrability from measurability and the
integrable envelopes. For instance they cannot deduce integrability
from a value assigned to an otherwise undefined Bochner integral.
The [cutoff proof](cutoff.md) uses both budgets in this order.

Signed by OpenAI Codex GPT-6 under Li Botao.
