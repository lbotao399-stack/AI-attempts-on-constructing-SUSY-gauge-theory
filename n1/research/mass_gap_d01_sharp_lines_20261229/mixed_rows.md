# Opposite chiralities and two independent sharp positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09. Operator Li Botao.
Author OpenAI Codex GPT-6, 29 December 2026 research packet.
Use [the same fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9eb248ac7947fc4d526403cf213bfc4d142b7da)
and all conventions, source hypotheses, brackets, orders of limits
and polynomial/rapid notation of [Lines §§1–2](sharp_lines.md).
In particular $X$ is the centered mixed inverse on the positive
complement. The physical period and output resolution are fixed
first. The one-probe estimates are for the original complete output
with one signed division. All statements concern ordered **row**
substitutions. Products of individually selected Wick contractions
have a different variation.

## 1. Two different bounds

Put a discrepancy row $f$ in the plus slot and $w$ in the minus slot.
Take $w$ from $B,F$ or $T$, allowing bounded linear combinations at
the fixed output. Use the same notation $Z_{cd}(f,w)$ as in Lines §5.
Reflect the signs for the reversed choice. A star leaves a slot uncut.
Write
$$
 {\cal D}(f,w)=\sum_{c,d\ge0}\|Z_{cd}(f,w)\|.
$$
We prove the following three estimates, all **before** any marginal
or sign cancellation across heights.

1. For $b>0$, $q/b\le P_N$, set $\rho_b(t)=\min(1,t/b)$. Then
   $$
     \left[\sum_{c,d\ge0}\rho_b(\max(c,d))\|Z_{cd}(f,w)\|\right]
                      \le\epsilon_N .                              \tag{1}
   $$
   In particular $b$ may be the physical height $a_N b_{\rm phys}$
   or any fixed inverse polynomial times $q$. This allows all kernel
   and multiplicity strata.
2. Let $G_b$ be the event that on **at least one** of the two
   chiralities there is at most one distinct height below $b$.
   Count zero if present on that side. Then
   $$
              [1_{G_b}{\cal D}(f,w)]\le\epsilon_N .                 \tag{2}
   $$
   No visibility, level spacing, ratio of singular values or
   bound on the dimension of the exceptional eigenspace is needed.
3. Use the full-column frame of Lines (2) and define
   $$
      M_0=\sum_{c>0}\|H_+ E_c X H_-^T\|,\qquad
      L=1+\|A\|_{\rm op}+M_0.                                      \tag{3}
   $$
   Set $L=1$ when $B\Pi$ has deficient column rank. Then
   $$
                      [L^{-1}{\cal D}(f,w)]\le\epsilon_N .          \tag{4}
   $$
   The estimate uses the **uncut** $A=h_+ X h_-^T$. In particular the
   cost does not contain the variation of this matrix over the heights.
   $M_0$ is confined to the two compulsory output spaces and vanishes
   when the kernel has at most one chirality. The quantities in (3) are
   invariant under unitary changes of the two output frames respecting
   their splitting. They are measurable on the rank strata.

Estimates (1)–(4) apply also to the difference between the $B,B$ and
$T,T$ words by telescoping. For every fixed $k$ the unrestricted
variation on $G_b\cup\{L\le x^k\}$ is therefore rapid.
The weight in (4) is a localization of an estimate. It is not a
replacement for the original gauge weight or the required norm.
The two examples in §5 show a difficulty in removing it.

## 2. Removing a high row on either side

Let
$$
  A_c(l,r)=l E_c X r^T,\qquad
  C_c(l)=l E_c X B_-^T \quad(c>0),
$$
and use the reflected formula, with the necessary transpose sign,
for a minus row. In the actual exterior expansion, removing the
positive row $fE_c$ gives
$$
 \|Z_{cd}(f,w)\|
 \le 1_{c=d}\Lambda |A_c(f,w)|
       +\|C_c(f)\|\,\|\mathcal W_s(w E_d)\| .                       \tag{5}
$$
Indeed its only possible partners are the other external slot
or a retained minus coordinate. The latter terms are the exterior
product of $C_c(f)$ and the remaining coefficient ket, up to the
order sign of moving that slot. Multiplication by a one-form has
operator norm at most its Euclidean norm. The argument holds even
if the remaining external row supplies a missing kernel coordinate.
The equality of heights in the direct term follows from
$E_c X=X E_c^T$ with the two chiralities understood. This is
[Edges (2)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
on every output coefficient.

For $l=f$ or $w$, put $C_b(l)=\sum_{c>0}\rho_b(c)\|C_c(l)\|$.
Orthogonality at both ends gives
$C_b(l)\le\|l\|\|B\|/b\le P_N$. Edges (5) also gives
$$
 [\Lambda C_b(f)] +
 \left[\Lambda\sum_{c>0}\rho_b(c)|A_c(f,w)|\right]\le\epsilon_N .    \tag{6}
$$
For clarity, use Edges at each of the finitely many fixed output
components and sum their absolute values, which dominate $\Lambda$.
Use each opposite output coordinate in turn in $C_b(f)$. If
$b\ne a_N$, one can pay $\max(1,a_N/b)\le P_N$ against the fixed
weight $\min(1,c/a_N)$. Equivalently, solve the uncut-$f$ expansion
for the direct term. The row projected on $c$ costs its norm times
the microscopic coordinate square sum with $f$ held, and the remaining
output terms cost at most a polynomial times $\|\mathcal W_s(f)\|$.
These are exactly [Signed (2)–(3)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md).
This derivation allows the displayed dependence of $b$ on $N$.

Write $Y_w=\sum_d\|\mathcal W_s(wE_d)\|$. With the all-coordinate
complete-pair sum $M$ of Signed (2), $Y_w\le\|w\|\sqrt{2\Lambda M}$.
Consequently
$$
 [C_b(f)Y_w]\le [\Lambda C_b(f)^2]^{1/2}
                  [2\|w\|^2 M]^{1/2}\le\epsilon_N .
$$
Here $C_b(f)^2\le P_N C_b(f)$, $q[M]\le C$, and the estimate
retains the zero atom. This proves (1) with weight $\rho_b(c)$.
For $\rho_b(d)$ remove $wE_d$ instead. The direct term is unchanged
in modulus and the other contribution is at most
$P_N[\sum_c\|\mathcal W_s(fE_c)\|]\le\epsilon_N$ by Signed (4).
Add the two bounds for the maximum. No quotient by $\Lambda$ was
used in this step.

For (2) note that
$$
 \left[\sum_c\|Z_{c*}\|+\sum_d\|Z_{*d}\|\right]\le\epsilon_N        \tag{7}
$$
by Lines (10), whose proof is independent of the relative chirality.
For example, when the minus side has a unique height $d_*<b$,
$Z_{c d_*}=Z_{c*}-\sum_{d\ge b} Z_{cd}$ for each $c$. This bounds
the whole variation by the first star sum plus twice the high
sum. If there is no such height only the high sum is needed.
Use the other star when the roles are reversed. These are pointwise
choices on the same history. This proves (2).

## 3. The full positive rectangle

Work on the full-column stratum. On its complement every ket with
both slots positive vanishes. Write
$$
 J_f=\sum_{c>0}\|f E_c U\|,\qquad J'_w=\sum_{d>0}\|V E_d^T w^T\|.
$$
By Lines (8), orthogonality, and (3) of that note,
$$
       [\Lambda J_f^2]\le\epsilon_N,\qquad
       [\Lambda (J'_w)^2]\le P_N.                                  \tag{8}
$$
Use the orthogonal splitting into vacuum and two-excitation components
for opposite charges. In the notation of Lines (2), $R=X-UA^\dagger V$.
The following upper bound keeps the two components separate:
$$
 \sum_{c,d>0}\|Z_{cd}(f,w)\|
 \le \Lambda\left((1+\|A\|_{\rm op}) J_f J'_w
                       +\sum_{c>0}|f E_c X w^T|\right).             \tag{9}
$$
The two-excitation norm costs the product of the two singleton
responses. The vacuum term $f E_c R E_d^T w^T$ has a diagonal
contribution at $c=d$ from $X$ and a contribution from $UA^\dagger V$
at **all** $c,d$. The derivation retains both, including their possible
cancellation on the diagonal. It uses no inverse on the kernel.
The first term of (9) after division by $L$ is paid by (8).

For the second term use $f=g+\tau H_+$ from Lines §2. Define
$$
   D_f=\sqrt q\,(\|gR\|+\|z\|\|V\|),\qquad
   z=gU .
$$
By Lines (3) and its complete-pair derivation,
$$
   [\Lambda(D_f^2+\|\tau\|^2+q\|\tau\|^2\|U\|^2)]\le\epsilon_N .     \tag{10}
$$
The middle term is bounded by $[P_s(f)]$. The decomposition of $X$
above gives
$$
     \sqrt q\,\|gX\|/L\le D_f.                                     \tag{11}
$$
For any $w$ under consideration,
$\sum_c|g X E_c^T w^T|\le\|g X\|\|w\|$.
Since $\|w\|\le\sqrt q P_N$, (10) and (11) bound this contribution
after division by $L$ in $[\Lambda\,\cdot]$ by a rapid quantity.

It remains to estimate $\tau H_+ X$. We do this separately for the
two kinds of opposite row. All inequalities below are at one draw.
For $w$ from $B$, its coefficients on $h_-$ and $H_-$ in the adapted
frame have bounded norm. The $H_-$ term costs at most $C\|\tau\| M_0$.
For the $h_-$ term use $X h_-^T = U D_-^{-1}$, where
$\|D_-^{-1}\|_{\rm op}\le 1+\|A\|_{\rm op}$. Thus
$$
 \sum_{c>0}\|\tau H_+ E_c X h_-^T\|/L
 \le\|\tau\|\|H_+\|\|U\|\le P_N\sqrt q\|\tau\|\|U\|.
$$
Both bounds integrate by (10) and $[\Lambda]\le C$.
For $w$ from $F$, write $w=g'+\tau' H_-$ in its own frame.
Use the transpose counterpart of (11) and the definition of $M_0$:
$$
 \sum_{c>0}|\tau H_+ E_c X w^T|/L
   \le P_N\|\tau\|D'_w + \|\tau\|\|\tau'\|,
$$
where $D'_w$ is the reflected discrepancy bound. Cauchy–Schwarz
with (10) on each side pays both terms. This argument does not
assume that $g'$ has a uniform row norm. Use $T=B-F$ for the
last case. This proves the positive part of (4) by (9).

Multiply the identities of Lines §5 restoring the two zero atoms
by the same $L^{-1}$ for **all** heights on the draw. Bound their
star terms by (7), including the entire deficient stratum. This
proves (4). It also explains why even a single zero atom cannot
just be omitted in the positive-height calculation.

## 4. Which extra moment would suffice

A sufficient condition for removing $L^{-1}$ in (4) is
$$
 \left[1_{\{B\Pi\ {\rm full}\}}\Lambda L^2
       \left(1+q(\|U\|^2+\|V\|^2)+\sum_i\|\tau_i\|^2\right)\right]
 \le P_N,                                                          \tag{12}
$$
where the $\tau_i$ are for the actual discrepancy coordinates on
both chiralities. It suffices to prove (12) on the complement of
$G_b$ alone. Indeed $J'_w\le\|V\|\|w\|$ so the first term of
(9) has an unweighted rapid bracket by Cauchy against $[\Lambda J_f^2]$.
For the second term the preceding proof costs $L$ times each
of $P_N D_f$, $C\|\tau\|$, $P_N\sqrt q\|\tau\|\|U\|$,
$P_N\|\tau\|D'_w$ and $\|\tau\|\|\tau'\|$. Use (10) on one
factor and (12) on the other. Finish with (7) as before.
Condition (12) is sufficient only. No such original-measure bound
is assumed in (1)–(4).

A variant makes no extra moment assumption. For a projection or
coefficient functional $P$ on the retained output of norm at most
one, only the scalar contribution in (9) needs localization.
If $\|P\mathcal W_s(\varnothing)\|\le P_N\Lambda/L$ on the
full-column stratum outside $G_b$, then
$[\sum_{c,d}\|P Z_{cd}\|]\le\epsilon_N$. Use (8) on the
unweighted two-excitation part and the stated bound on the
vacuum component. The observation must be the same across a star
subtraction, or satisfy the bound via a common dominating projection.
For example on the kernel-free stratum, projecting away all terms
that occupy a chosen leading singular coordinate on one side has
norm ratio $(1+\|A\|_{\rm op}^2)^{-1/2}$ on the vacuum, by its
factorized exterior expansion. For nonzero $A$ fix a measurable
choice inside any top tie. This retains arbitrary degree on the
remaining coordinates and requires no spectral separation. The
identity observation need not obey this bound.

## 5. Two obstructions to a deduction from the probe estimates alone

The following paired exterior models test the logic of the estimates.
They do not assert that the original gauge measure realizes these
distributions. Measure all rows in units $\sqrt q$ and the mixed
kernel in units $1/q$ throughout the examples. Thus $q=1$ in the
formulas for the dimensionless responses. Tensor each displayed
real entry with $I_2$, a quaternion scalar. Take $s\to\infty$ faster
than every power of the running parameter, $\delta=1/s$. In both
examples use $F_+=\delta B_+$, $F_-=0$, $T=B-F$. In particular the
discrepancy has rapid row norm even before integration.

**Two positive heights.** On the exceptional draw take
$X=\operatorname{diag}(s,s/2)$ and $h_+=h_-=(1,1)$ with no
compulsory columns. Then $A=3s/2$, $\Lambda/p_0=1+A^2$ and
$\|U\|+\|V\|$ stays bounded. Give this draw vacuum-weighted mass
$s^{-2}$, and the complementary draw, $X=0$ with the same rows,
mass $1-s^{-2}$. These are the masses $p_0\,d\mu/{\cal Z}$,
so the vacuum bracket is one. Both $[\Lambda]$ and
$[\sum_e P_s(e)]$ are bounded. For a coordinate of $F_+$,
the complete-pair weight gets a factor $\delta^2$ and the
corresponding $B_+$ line is a permitted retained line. With
or without one microscopic probe, the resulting complete subsets
are a subfamily of the unmarked subsets. Thus all four bounds of
[Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md)
hold, with rapid discrepancy terms.

Use first coordinates $f=\delta h_+$ and $w=h_-$.
Take the first height in $f$ and the second in $w$. The direct
contraction is zero. The **single** vacuum projection of the mixed
coefficient already contributes
$$
 s^{-2}(1+A^2)\,\delta\,\frac{s^2}{2}\frac{A}{1+A^2}
     =\frac34
$$
to the original integrated absolute error. This calculation uses
the full output ket. It is compatible with rapid star sums because
the off-diagonal scalar can cancel against a diagonal scalar.
Here $M_0=0$. This is an obstruction to dropping the $A$ term
using just the one-probe inequalities.

**Compulsory lines on both sides.** On a singular draw give each
chirality one compulsory and one positive quaternion line, with
$X=s$ on the positive part, $H_+=H_-=(1,1)$ in the order
(kernel, positive), and no $h$ rows. Give this draw unit integrated
compulsory weight and retain a regular draw of unit vacuum weight
with $X=0$ for the denominator. Thus the singular draw has $p_0=0$
and contributes no vacuum mass. It has $\Lambda=\kappa$, $A=0$
and $M_0$ of order $s$. A single inserted microscopic coordinate
either vanishes or replaces a compulsory coordinate. With only one
extra coordinate there is no opposite surplus, so the singleton
sum and hence the one-probe complete-line sum are bounded.
The preceding subset argument pays the discrepancy probes again.
But the two positive slots have contraction $\delta s=1$ multiplying
the compulsory ket, with no excitation part. The zero atom on each
side restores the star cancellations. Thus $A$ alone is insufficient
on the general algebraic rank strata.

The [finite replay](check_sharp_lines.py) also computes these
quantities directly in the exterior array. The open analytic
question is whether the **actual** measure and rows suppress these
joint tails, by (12) or by a weaker argument. Even a proof of the
two-row estimate on this whole measure would leave the higher
independent sharp rows and the specified contact operations to be
checked in U09.

## 6. A necessary and sufficient residual

The preceding weights can be replaced by an **exact** test for
the two-slot problem. Use the unrotated retained vector and
$C_d(w)$ of §2, for the minus row in the specified order. Put
$$
 O=\sum_{d>0}\sum_{c\ge0,\ c\ne d}
       \|C_d(w)\wedge\mathcal W_s(fE_c)\|,\qquad
 S_1=\sum_{c\ge0}\|Z_{c*}\|,\quad S_2=\sum_{d>0}\|Z_{*d}\|.
$$
At every rank,
$$
              O\le{\cal D}\le S_1+2 S_2+4 O .                     \tag{13}
$$
Indeed for $d>0$, $c\ne d$ there is no direct partner for
$wE_d$ except in the retained output. The summand in $O$ is
exactly $\|Z_{cd}\|$. Eliminate the column $d=0$ with the row
stars, paying $S_1$ plus twice the variation in all remaining
columns. In each remaining column eliminate its unique diagonal
entry with that column's star. This proves (13), also checked
in [SharpLines.off_diagonal](SharpLines.lean). By (7) the
unweighted two-slot rapid estimate holds **if and only if**
$[O]\le\epsilon_N$. The summands with $c=0$ are needed, as
the second example in §5 shows.

This criterion is entirely in terms of one filtered discrepancy
and retained row pairings. In fact for $C_d(w)\ne0$ let $P_d$
be the orthogonal projection onto the exterior space with the
one complex direction $C_d(w)$ unoccupied. Then the summand is
$\|C_d(w)\|\|P_d\mathcal W_s(fE_c)\|$. This follows by putting
the normalized direction first in a unitary basis. Thus a large
raw pairing only matters when the corresponding retained
direction is still available.

There is a further simplification when the $f$ row has no zero
component. On the full-column stratum define
$$
 O'=\Lambda\sum_{d>0,c>0,\ c\ne d}
          |fE_c U A^\dagger V E_d^T w^T|
$$
and put it equal to zero on the complement. If $f\Pi=0$ then
$O'\le O\le O'+\Lambda J_f J'_w$, by the orthogonal splitting
in §3. All positive kets vanish on the deficient stratum.
Consequently $[O']\le\epsilon_N$ is necessary and sufficient
in that case by (8). The same implication holds on an event
by multiplying all bounds by its indicator.

[Interpolation (11)](interpolation.md) gives another original
weighted estimate for $w$ a retained combination. It removes
one arbitrary positive height from the visible raw pairing
cost when $w\Pi=0$ and extends to many independent sharp rows.

Signed by OpenAI Codex GPT-6 under Li Botao.
