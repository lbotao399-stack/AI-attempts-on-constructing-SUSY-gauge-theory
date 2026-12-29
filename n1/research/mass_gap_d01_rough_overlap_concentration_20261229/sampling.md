# Sharp comparison with several separated microscopic concentrations per cell

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. A test just on the original spectral projection

Use [Windows §1](windows.md) and the conventions of
[Setting §§2–4](../mass_gap_d01_paired_cell_sampling_20261229/setting.md).
Take $M\ge1$ the fixed maximum number of ordinary complex slots,
$\delta=1/(64M^2)$, $h$ an allowed *physical* sampling radius with
$h^{-1}\le C_*$ and a single height window
$0<b\le\min(Ca,1/2)$ with $q/b\le C_*$. Put
$$
                P_b=\mathbf1_{[0,b)}(|D|).
$$
This includes both chiralities and all exact zeros. Take
$1\le r=o(R)$, $R\to\infty$, $tR^2=o(1)$ in **lattice units** as
in Windows. In each physical ball $B$ of radius $64h$ about a site
allow at most $K_N\le C_*$ small lattice balls $B_r(z_i)$ whose
centers are mutually more than $8R$ apart, and let
$A_i=B\cap B_r(z_i)$. The families may depend on the ball and draw.

Assume there are subspaces $D_i$ supported in $A_i$, each an
orthogonal sum of at most **two chiral quaternion lines per small
ball**, allowing either sign for each line, with
$$
        \left\|(1-\textstyle\sum_i\Pi_{D_i})\mathbf1_B P_b\right\|
                     \le\sqrt\delta/2 .                              \tag{1}
$$
Here and below the norm in a test is the Hilbert operator norm.
Require in addition **either** of the following.

* $K_N\le(R/r)^{o(1)}$.
* Each listed small ball has $\|\mathbf1_{B_r(z_i)} P_b\|
  \ge(r/R)^{o(1)}$ with a common rate.

An empty family is allowed. These are assumptions on an event
$\mathcal A$ with uniform bounds and rates. They involve neither
the uncut error column nor a bound on the total spectral rank.
The spatial error in (1) is for the full spectral subspace,
not a test on the individual eigenvectors of one basis.

**Conclusion.** On this event
[Transfer (4) and §4](../mass_gap_d01_paired_cell_sampling_20261229/transfer.md)
hold at the prescribed fixed orders. For clarity, write $W_{\bf c}$
for the original whole centered coefficient on a specified tuple
of **all** actual heights, including a possible comparison row $f$
resolved as well. Use up to $M$ ordinary rows of counting norm
at most $C_*\sqrt q$, with the optional $f$ an original row of
$F=B_{s,N}-T$ including its multiplier. Then
$$
 \boxed{\quad
 \left[\mathbf1_\mathcal A\sum_{\bf c}|W_{\bf c}|\right]
     \le\begin{cases}
              C_* &\text{without the extra row},\\
              C_* L^{-u/8} &\text{with }f .
        \end{cases}\quad}                                           \tag{2}
$$
Here $u=\lceil N^\theta\rceil$, $0<\theta<1$, and the allowed
costs are those of Windows §3. Thus on this event the absolute
variation of the replacement error is rapid under arbitrary joint
sharp masks, also at the original physical cut $c/a$. Use the
original physical contact expansion as in Transfer §4. No spectral
partition enters the definition of the bare action or the measure.

## 2. Make each retained small ball supply a physical witness

Call a small ball paid if
$U(z_i,R;64t)\ge S_0$ in [Concentration §1](concentration.md)
and Windows §1. Under the second test, (3) of Concentration makes
all small balls paid eventually. Under the first test, delete all
unpaid ones. The norm lost in (1) is at most
$$
 C \sqrt{K_N}(r/R)^\alpha=o(1)
$$
by Concentration (1) with $\eta=27/4-S_0>0$, orthogonality of
disjoint supports, and $bR=o(1)$. Thus the remaining sum satisfies
(1) with $\sqrt\delta$ on the right. Every site of each retained
$A_i$ is in $H_1$. For sites in **different** retained balls the
sets $\mathcal B_x$ are disjoint by the center distances,
$r/R\to0$ and the bounded face diameter.

For the marked problem take the actual extra minus column $g$
of Setting (1). The space $V_b$ of
[Variants §1](../mass_gap_d01_paired_cell_sampling_20261229/variants.md)
is the orthogonal sum of the range of $P_b$ and at most one
additional quaternion line $D'$ (the projection of $\mathbb H g$
off the range). This line may be concentrated anywhere.

## 3. Local frames for the tensor recovery

Take the inner target threshold $b/2048$ and its space $V$
with the same optional column. Then $V\subset V_b$. As in
[Recovery §§1–3](../mass_gap_d01_paired_cell_sampling_20261229/recovery.md),
choose a common offset retaining at least $7/8$ of the squared
norm of the ordinary tensor supported on $V$ in each slot.
Each retained core $C$ lies in some tested ball $B$. Restrict
the paid subspaces there to $C$, retaining their linear spans.
Call their orthogonal sum $D_C^0$. The restrictions have ranks
at most two each, and the supports for different $i$ stay disjoint.
Adjoin
$$
              (1-\Pi_{D_C^0})\mathbf1_C D'
$$
as **one** further designated line when nonzero, obtaining $D_C$.
Indeed $\mathbf1_C D'$ is contained in $D_C$.
For every $v\in V_b$ we now have
$$
       \|(1-\Pi_{D_C})\mathbf1_C v\|\le\sqrt\delta\|v\| .            \tag{3}
$$
Use the orthogonal decomposition on the whole torus before
restricting. For the $P_b$ component restrict a best approximation
in $B$ to $C$, then use best approximation in $C$.

Use the frame space $U_C=\mathbf1_C V + D_C$ with a chiral paired
basis first adapted to the distinct paid subspaces, then the extra
line, then the rest. Its plus complex dimension is at most
$R_++k+4K_N$, where $R_+$ is the complex positive plus rank in
the inner target and $k$ its plus kernel dimension. Here $R_+$
plays the role of the variable $R$ of Recovery, which in that
reference is a rank. The sum of dimensions is bounded by this
quantity times $J_1$ of Recovery (2). This enlargement avoids any
need for the projections of the paid lines to $\mathbf1_C V$
to remain spatially supported in their own small balls.

Allow a single visit in the whole frame of a core. For repeated
visits require **all** its coordinates to be designated. The loss
for each ordered pair of slots is at most $\delta$ times the
original squared norm by Recovery (4) with (3). Its slicing
argument uses the whole tensor and orthogonality of distinct cores.
This applies even with the enlargement of $U_C$, since the original
tensor restricted to $C$ already lies in $\mathbf1_C V$ there.
Thus at least $55/64$ of the squared norm survives. Alternation
kills any repeated complex coordinate.

## 4. Complete the lines in their actual small balls

Use [Packets (3)](../mass_gap_d01_paired_cell_sampling_20261229/packets.md).
A line supplying both complex members is one double label on the
two positive sides. Every other member gives a single label.
Fix the cell assignments and line patterns. Each positive side
in a given cell has $k'$ distinct ordinary lines. For $k'\ge2$,
at most one can be the extra line in §3, and at most two can
come from each paid ball. Thus there are at least
$\lceil(k'-1)/2\rceil=\lfloor k'/2\rfloor$ different paid balls
on **that side**. The choices on the two sides need not agree.
This argument works also after deletion of any number of ordinary
coordinates. In particular deletion of one member of a double
label leaves an allowed single.

Fix the designated indices for repeated cells. There are at most
$C_*$ choices since there are at most $2K_N+1$ designated lines
per core, at most $J_1$ cores and a fixed number of slots. For
each required witness line complete the sum over a physical paired
basis **on the intersection of its small ball with the core**.
Complete all remaining fixed lines in their cores. An unrestricted
singleton is summed by completion in its core as usual. Each step
holds with all other arguments fixed, by positivity and invariance
of the sum of a complete pair over a change of paired basis.
After the enlargement all the actual physical witness sites on
this side lie in $H_1$ and have disjoint $\mathcal B_x$.
They are themselves ordinary mass positions. No sum over centers
or over choices of local frames is needed. Additional separated
physical positions from the large-rank argument are singleton
blocks, with the extra mark kept out of the block count.

We may now drop the draw-dependent restrictions, keeping just the
conditions in Windows (1) in the resulting physical sums, or the
ordinary separated estimate of Packets if that side has no repeated
cell. Sum over the finitely many block partitions and witness slots
to obtain a uniform upper bound on the whole space of draws.
Exactly as in [Several §4](../mass_gap_d01_paired_cell_sampling_20261229/several.md),
take the product of the two positive bounds, sum independent
indices on the two sides, then take the square root. Integration
uses Cauchy–Schwarz on this same measure. The replacement of the
power $1/16$ in Several by $1/128$ is harmless since it still beats
$L^{-u/4}$ times any fixed number of allowed costs. This gives
Several (6) for these lists. In the marked estimate the uncut
mark occurs on one side, with its original gain when separated
and the distance estimate of Windows §3 otherwise. The other side
is unmarked. This reasoning never divides by a vanishing vacuum
coefficient.

## 5. Rank and passage to whole heights

It remains to check that the enlarged frames allow the high
ordinary form to be restored uniformly. For a union of at most
$M+1$ tested balls, impose orthogonality of the restriction
to each local approximating space of §2. On the broad minus space
this removes at most $\ell=4K_N(M+1)$ complex directions.
The squared norm on the union is then at most $(M+1)\delta$
times the full squared norm. The exterior lower bound of
Setting (3) thus holds with $\nu=1/2$. On the positive plus
target, removal of the old balls alone leaves trace at least
$\nu^2(R_+-\ell)$, by applying the same subspace argument to
an orthonormal basis of the common kernel of the constraints.

In [Extension §§1–4](../mass_gap_d01_paired_cell_sampling_20261229/extension.md)
use the constants of Several §5. If
$\nu^2R_+\ge128J_0(2M+2+\ell)$, trimming the separated interiors
retains trace at least $\nu^2R_+/64$. The extension gain
$\nu^4 D\sqrt{R_+}/32$ applies, where $D$ here is the scalar
singular-weight lower bound of Variants §2. The choices are
compatible with $b\nu^4/128=b/2048$. Each old list uses at most
$M$ cores or additional positions and all its frame members
are supported in the prescribed cores. Those are precisely the
support facts used in the old-tuple deletion and transform
argument of Extension. No bound there depends on the number of
other basis lines of an occupied cell.

For $k>2M+2$ the compulsory kernel already makes all the relevant
words zero. Otherwise the omitted Hilbert–Schmidt cost in Transfer
(1) is at most $G\sqrt{J_1(R_++k+4K_N)}$. It is bounded by $C_*$
below the rank threshold and by $C_*$ times the extension gain
above it. Here $G$ is the operator bound for the omitted form
at the inner target. Both $J_0,J_1$ are bounded by $C_*$. Apply
Transfer §1 to the tensor with only ordinary positive incidences
outside that target removed. Every matching leaves an allowed
sublist by §4, and every extension pair is paid with two of the
vacated ordinary slots. The total order remains at most $M$.
This proves the needed restricted estimate for the original
target tensor and its one possible high minus partner.
Transfer §2 then proves (2) on the full spectrum. Its parity
argument fixes at most one possible height for the mark on each
of the retained tuples of ordinary heights. Thus the reason we
could leave the mark uncut in the positive estimates is preserved.

**Scope.** The conclusion admits arbitrarily many occupied
microscopic regions within one physical sampling ball as $N$
increases, subject to (1) and the stated count or mass condition.
For instance the first alternative permits a growing polylogarithmic
number if $R/r$ grows as a power of $N$. A cluster of three
localized quaternion lines in the same small ball is not covered
in general. Neither is concentration at an uncontrolled intermediate
length. The test is sufficient and has not been proved on the
whole selected ensemble. There is no assertion of a new grade.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
