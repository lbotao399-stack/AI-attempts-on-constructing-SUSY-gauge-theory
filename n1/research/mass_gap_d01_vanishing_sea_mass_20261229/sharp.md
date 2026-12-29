# Unweighted variation on all heights at arbitrary fixed degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Take [Start (1)](start.md), with the **positive** lower endpoint.
Every coefficient below is in the original units of this same
massive theory. Use the physical centered factor of [Source (1)](source.md)
and the alternatives for marking the fine contact in
[Cuts §1](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md).

## 1. A comparison on the entire power of the spectrum

At fixed $s,d$ first display the ordinary microscopic arguments
of the coefficient. These are the rows of $B$ or fixed bounded
combinations of them and the elementary measured rows $g$ of
[Paths §1](paths.md). Include both chiralities. Other factors
are the exact nonspectral contacts, operators and physical
coefficients specified below. On an ordinary contraction of
two rows $x,h$, the mass-dependent spectral entry at $d_c$ is
$$
        (1-m)A^m_c(x,h)+\iota\, x E_c C^{-1} h^T,                  \tag{1}
$$
where $\iota$ is one on a marked raw contact and zero otherwise.
The index $c$ includes zero. An unmarked fine unit contact, if
present, is assigned separately just once. The signed exterior
coefficient on these entries uses the normalization of Source §1.

Use a separate height label on every spectral slot with no
identification between distinct slots. One can instead mark
ordinary lines independently, using the same height on their
two ends by Source §2. For specified endpoints of a line the
off-diagonal height coefficients are zero. The formula includes
all signs and all assignments of the slots to the ordinary
contractions. Separate a finite list of contact patterns first
if they use different numbers of spectral labels. A repeated
row has its own source at each occurrence. Keep all labels
distinct until the final extraction.

Define the comparison by replacing $B$ by $T$, with the
same bounded combinations, and $g$ by zero **on the spectral
arguments**. One may do this on all ordinary propagators,
including any uncut ones, or on just a specified sublist of
arguments. Keep the original nonspectral entries on both sides,
including the whole incident equation action. Write $Y(\mathbf c)$
and $\widetilde Y(\mathbf c)$ for the actual and comparison
undivided coefficients, before integrating the gauge history.
Then
$$
 \boxed{\quad
 \left[\sum_{\mathbf c}
        |Y(\mathbf c)-\widetilde Y(\mathbf c)|\right]_m
 \le P_N \rho^{-K}\left(L^{-u/8}+a^{2/5}\right)
 \quad}                                                            \tag{2}
$$
for a finite $K$ depending on the list. A restriction to any
subcollection of these assignments is allowed. In particular
there is no weight tending to zero with $c$ in this estimate.

**Proof.** The sum of absolute entries of (1) on a draw is
at most $P_N/\rho$ by Source (3)–(4) and the counting norms.
The sum for the unit contact alone costs $aP_N$.
For one changed end apply Source (4) and
[Columns (1)](columns.md) or Paths (1) to get
$$
 \begin{aligned}
 \mathbb E_m\sum_c|A_c^m(lF,h)|&\le P_N \rho^{-1/2}L^{-u/8},\\
 \mathbb E_m\sum_c|A_c^m(g,h)|&\le P_N \rho^{-1/2}a^{2/5}.
 \end{aligned}                                                     \tag{3}
$$
One may split the finitely many chiral coordinate components
of the error first, then bound their coefficients absolutely
on every draw. This includes observing coefficients chosen
after seeing the gauge history. A general measured row is
estimated first with its actual transports and deterministic
budgets, as in Paths §1. Only the multiplier **outside**
that estimate is arbitrary.

At $m>0$ the factor $p_m$ occurs **once** in every term of
the entire Gaussian coefficient. For a fixed pairing telescope
the replacements one end at a time. Use (3) on the changed
end. Sum all the other absolute entries on the same draw,
using the pointwise bound. The sums over independent height
labels factor on each pairing after this majorization, or
are bounded by that product when there are restrictions.
The number of pairings and substitutions is fixed. The
pointwise bounds for the exact incident entries, including
$F_{\rm eq}C^{-1}B^T$, and all other fixed contact coefficients
are polynomial by Paths §§2–3. Thus after integrating with
the one probability weight $\mathbb E_m$, (2) follows.
For the fine unit contact one may equally omit it from the
comparison with the additional cost $a P_N\rho^{-K}$.
The right side of (2) is rapid by Start (2). This use of
absolute values on individual pairing **differences** exploits
the true sea mass. It makes no assertion on separate singular
Wick expressions at zero mass. $\square$

On each finite spectrum every partition into sharp cells
is a coarsening of the assignment by distinct heights.
The triangle inequality gives the same bound as (2) on
the total variation of the comparison difference on any
such partition, with cells chosen jointly and measurably
on the draw. Conversely, the finest assignment is itself
allowed. The estimate therefore controls the requested
order of absolute value and integration, on both sides of
a threshold and inside the low portion. It is also valid
with arbitrary joint masks of modulus at most one.

## 2. The high contribution and the low value

Keep $b>0$, $H<\infty$. Use arbitrary high weights
$|w_c|\le H\min(1,d_c/(ab))$ as in
[Edges (3)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
This includes the original rule with $c$ in place of $d_c$,
as $c\le d_c$. On two comparison rows the pointwise
summed high cost is at most
$$
             C H (1+b^{-1})(1+N)^{-\delta}                         \tag{4}
$$
by the second counting bound in Columns (1), since
$\|E_c K_m\|\le1/d_c$. It is zero on a removed measured
endpoint. This estimate uses the physical unit $a$.

Prescribe any nonempty matching of $r$ high pairs. Sum their
absolute values over the heights and keep the **whole**
remaining coefficient uncut, including its equation and
birth terms. In the exterior expansion this is the coefficient
with those $2r$ positions deleted, times the ordered product
and the permutation sign, exactly as in Cuts (3). A deleted
ordinary position cannot also carry an equation incidence.
Replace just the high pairs by their comparison versions at
rapid integrated error by (2), leaving this remainder intact.
For the resulting product use (4) on every pair and the
bounded integrated absolute norm of the true remaining
coefficient from Paths §3. Thus the total is at most
$$
             C_{b,H}(1+N)^{-r\delta}+\text{a rapid bound}.           \tag{5}
$$
There is no inverse power of $\rho$ on the first term of
(5). A pointwise estimate on the uncut complement using
only the inverse mass would lose this conclusion.

Low choices on the remaining ordinary lines are obtained
by multiplying by the high subtraction exponential of
Cuts (2). At fixed degree this expands into finitely many
additional disjoint matchings with the same signs as in
Cuts, hence still satisfies (5). In particular the difference
between the grouped all-low coefficient and the uncut one
tends to zero in absolute integral. The same is true for
every pattern requiring at least one high line with the
other low choices grouped. The estimate for that **value**
and (2) for the **comparison error** are different. We do
not multiply (4) by an arbitrary absolute low variation of
the comparison word to prove (5).

**An independent bound on the comparator inside the
window.** In (4) one can replace $b$ by a smaller
positive number $\kappa$ and put an arbitrary mask
of modulus one on $\kappa a\le c<ab$. This gives
a summed price $C(1+\kappa^{-1})(1+N)^{-\delta}$
on that part of the original low interval. For example
take $\kappa=(1+N)^{-\delta/2}$ at fixed plateau.
For the even smaller portion including $c=0$, replacement
of $1/d_c$ by $1/m$ gives
$C(1+N)^{-\delta}/\rho$ on the entire sharp pair.
Thus there is a separate estimate on the **new**
arguments, even though that last bound need not
tend to zero. For a fixed nonempty matching on the
first portion the same grouped-complement estimate
as in (5) tends to zero. One can include this statement
on the diagonal by increasing its onsets so that
$(1+N)^{-\delta/2}$ times the fixed-level costs tends
to zero. This gives one slowly decreasing inner scale,
not arbitrary moving thresholds.

## 3. Physical operators

At a fixed start $t\le s$ write every retained argument
as a combination with the actual lower product $B_{t,s}$,
with any prescribed earlier reads included. At fixed levels
these matrices have bounded row costs. Apply the ordered
procedure of Cuts §3 on the physical slots before or after
making this finite substitution, retaining a separate label
for every occurrence when masks differ. This keeps even
coincidences where a simplification of unfiltered words by
alternation would be invalid. The estimates for a fixed
output basis imply those for its full exterior vector by
summing the finitely many coordinates.

Use [Products §§1–5](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
and the fixed scalar convention in [Selection](selection.md).
At fixed $s,t,d$ the **absolute** coefficient costs of the
prescribed operator expansion, with all local Taylor and
scalar terms, are bounded as established in Cuts §3.
Their gauges and all the lower choices can be retained.
Multiplication by bounded gauge averages and by a unit
Borel test after these expansions preserves the bounds.
Apply the estimate on each complementary sublist with
its proper exterior sign, and convert the left-source
odd order to the field order just once by
$(-1)^{p(p-1)/2}$ for $p$ odd external labels in that
conversion. This concludes the fixed-level proof including
all physical contact terms.
