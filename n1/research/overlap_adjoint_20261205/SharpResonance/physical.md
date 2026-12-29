# The physical sublists, contacts and the two limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input e66fb8616ac367260cff3679c71cb8546f0efd82](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

## 1. Which error is estimated

Use [Comparison (1)–(9)](comparison.md) with all the hypotheses
of [Positive](positive.md) and the actual prescription of
[Physical §§1–4](../overlap_window_physical_dec28.md).
This gives an alternative comparison in the sense of
[the frozen decision §C](../../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md).
In place of changing an incoming row from $B$ to the rotated
row $T$ of [Interval (2)](../overlap_window_interval_dec28.md),
change the **entire centered source polynomial** to Comparison (7).
Use the same physical rows $B$ throughout. Every exponential
of prescribed contacts and every physical coefficient is held
fixed. The comparison reads only positive sea Pfaffians and
their bounded centered propagators at prescribed nonzero
masses, with no data from the massless Pfaffian or its minors
in the numerator. The original vacuum remains the divisor.

In the notation of that decision, let $I$ be any subset of the
ordered ordinary occurrences. For each $i$ in $I$ use any
partition into cells $C_i$ of the true singular heights in
the specified portion of the spectrum. There is a separate
cell choice at each position. Denote the full undivided
coefficient by $W^B_{I,C}$ and the comparison by
$\widehat W_{I,C}$. On the selected diagonal below,
$$
 \boxed{\displaystyle
  \sup_{\mathrm{admitted\ unit\ tests,\ partitions}}
   \left[\sum_{\substack{C\\\mathrm{cell\ tuples}}}
           \|W^B_{I,C}-\widehat W_{I,C}\|\right]\longrightarrow0 .} \tag{1}
$$
Both the error and the inputs are evaluated on the same links,
with the same history and with the output before any marginal.
The claim includes distinct low heights on opposite chiralities
beside the entire retained ket. It includes mixtures of sharp
low and high slots and the whole zero eigenspace. It concerns
whole antisymmetric coefficients. We give no bound on independent
absolute values of individual low Wick matchings.

In particular this is a **different** approximation from
$B\to T$. It makes no inference that
$\mathcal W_s((B-T)_+ E_c,w_-E_{c'})$ is small after an
absolute double sum for that particular $T$. The two-line
countermodel of [Mixed §5](../../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
explains why that would require an additional argument.
The comparison here requires no gauge test of nonresonance,
and its error remains small without identifying close heights.

## 2. Uncut rows, arbitrary cells and prescribed high pairs

For an ordinary slot use its own row on the entire assigned
cell, and sum over the entire height set in an uncut slot.
Comparison (9) proves (1) on a centered list by additivity
and the triangle inequality. One may leave an unmodified
output or extract any fixed sublist. Joint multipliers of
modulus at most one, including those chosen after the draw,
preserve the upper bound. Extraction at $z=0$ in Comparison
means the constant term, not a normalized conditional expectation.

For clarity consider also the pair convention of
[Cuts (1)–(3)](../overlap_window_contacts_dec28.md).
A required disjoint high pair removes its two arguments in
their original exterior order and leaves the rest whole.
Use (1) of Comparison on that pair at positive mass.
For real $z$ the entry on a true height $c$ is its entire
restriction. On $c\ge ab$ at fixed $b>0$ the series in $z$
of the entry has absolute sum at radius $R=\rho/2$ at most
$$
 \frac{c\sqrt{1-c^2}+R(1-c^2)}{c^2-R^2(1-c^2)}
             \,\|r_i E_c\|\,\|r_j E_c\|
       \le \frac{2}{c}\,\|r_i E_c\|\,\|r_j E_c\| .                  \tag{2}
$$
Indeed sum the even geometric series and its linear multiple
in Comparison (2). For a whole tie use the operator norm on
it, using $E_c^T C=C E_c$. The inequality holds eventually
since $R/(ab)\to0$. Summing the pair costs at most
$2\|r_i\|\|r_j\|/(ab)$ by orthogonality. Restoring a raw
identity pair adds at most $\|r_i\|\|r_j\|$, also at $c=0$.
The two massless chiral blocks and the new same-sign terms
of (2) are included with their actual signs. If a prescribed
mask keeps only the mixed entry at a high pair, the same
bound holds for that block.

Multiply these series by the one on the whole remaining word
**at the same mass**. Their absolute series norms multiply
as upper bounds, also with joint restrictions on their
heights and the remaining slots. Use Comparison (3) on
the remaining centered ket, then the polynomial cancellation
and tail in Comparison §3 on the whole product. An uncut
or grouped-low complement on designated pairs uses the
finite expansion of Cuts (2) with the same signs and
the same estimate on every additional high pair. This
argument uses the power series only on explicit high pairs.
An individually isolated low inverse does not have such
a uniform disk. Sharp low *slots* are treated inside the
whole coefficient by (3) of Comparison. If both ends of
an ordinary propagating line are assigned cells, only a
common height can contract them. Impose the intersection
with the prescribed skew ordering. Do not delete a low
pair from an alternating word and bound its inverse alone.

For the additional smooth high removals in
[Edges (3)](../overlap_window_edges_dec28.md) with
$|w_c|\le H\min(1,c/(ab))$, separate any part supported on
$0<c<ab$ before using (2). Here use the prescribed bounded
pair unchanged in the comparison. On this interval write
$D=U|D|$ for the polar decomposition, with $U$ zero on the
kernel. The mixed pair matrix on $E_c$ is
$$
          \frac{w_c}{c}\,E_c(U^\dagger-c)C^{-1}.
$$
The circle identity gives
$\|E_c(U^\dagger-c)\|=\sqrt{1-c^2}$ on a nonempty height.
Thus the absolute height sum between the two rows costs
at most $H\|r_i\|\|r_j\|/(ab)$ by orthogonality.
This uses the original bounded polar multiplier and no
Pfaffian minor. Only this explicit pair is held fixed.
Apply Comparison (9) to the full complementary source as
above. In particular there is no expansion of an isolated
massive resolvent in a disk larger than its nearest pole.
The same split works with the actual positive lower bound
for a finite list of different physical thresholds.

## 3. Contacts, physical operators and uniformity

Use [Contacts (1)](../overlap_joint_schedule_contacts_dec26.md)
with $F_{\rm eq}$ the original elementary equation rows before
$D$ and $V$ the ordinary measured rows before $\sqrt a$.
Use the combined equation subtraction and its resulting
no-self-pair convention. Write $N_{\rm birth}$ for the
original birth matrix. With equation, ordinary and output
sources $\xi,\eta,\zeta$, respectively, the contact exponent
for the raw choice is
$$
 \begin{aligned}
 &\sqrt a\,\xi^T F_{\rm eq}C^{-1}V^T\eta
    +\tfrac12\eta^T N_{\rm birth}\eta
    +\tfrac a2\eta^T V C^{-1}V^T\eta\\
 &\quad+\xi^T F_{\rm eq} C^{-1}B^T\zeta
       +\sqrt a\,\eta^T V C^{-1}B^T\zeta
       +\tfrac12\zeta^T B C^{-1}B^T\zeta .
 \end{aligned}                                                      \tag{3}
$$
This is one **common** exponential outside the comparison
on the centered arguments $\sqrt a V^T\eta+B^T\zeta$.
No factor of $\sqrt{1-z}$ acts on (3).
Use the actual incident deletions for centered alternatives.
Keep the covariance $a(\min(h,h')-1)/2$ on noisy widths $h,h'$
with both original paths, including on repeated connectors.
For a spectrally resolved raw identity pair use
$r_i E_c C^{-1} r_j^T$ as in Edges, with the low zero
term retained. Hold mixed equation contacts, births,
operator compensations and scalar terms fixed. In particular
the zero contact is not erased from an individually designated
pair using a cancellation valid only on the full zero form.

At fixed $s,d$, [Measured (1)](../overlap_window_measured_dec28.md)
and Interval (2) give $\sqrt a P_N$ per centered ordinary row.
Here and below $P_N$ without an argument is a polynomial in
$1+N$. The bounds in Contacts §§1–2 on every sublist and the
pointwise row bounds just cited give polynomial cost for (3),
including all incidence choices. In fact an equation before
$D$ costs at most $a^{-1/2}P_N$ and each incident ordinary
row has the compensating $\sqrt a$. The finite output
dimension can enter the constants. No estimate on the
limit of an individual divergent microscopic counterterm is
needed. Expand (3) on each inherited ordered sublist, keeping
both the sign of extraction and the single change to field
order. Apply Comparison (9) and (2) above to what remains.
Bounds on a coefficient of the error allow any such polynomial
cost. The comparison is linear and uses the **same** scalar
weights on every sublist. Taking separate weighted sums and
then multiplying them would give a different source.

For the physical operators keep the delayed prescription at
$t\le s$ of Cuts §3 and Physical §§2–3. Use the actual
$B_{t,s}B$, clovers, paths, references, multiple increments,
Taylor subtractions and the uncut scalar of
[Sewing §4](../overlap_joint_schedule_sewing_dec26.md).
The sum of absolute coefficient costs at fixed $t,s,d$ is
bounded by Cuts §3 and [Products §5](../overlap_schedule_products_dec26.md).
Keep separate labels on repetitions before imposing masks.
This includes the six bilinears, the curvature–spinor fields,
their derivatives, all allowed higher products, local and
ray rows, gauge observations and all coincidences. The
coefficient loss for a fixed basis and any fixed list
is therefore at most a fixed power of $a^{-1}$ times a
polynomial in the depth. Comparison (9) beats it before
taking any graph variation. For completed lists and joint
smooth tests use exactly the summable coordinates and Fourier
majorant of [Diagonal §4](../overlap_window_diagonal_dec28.md),
including the derivative count there. A single slot uses
its entire prescribed row. This gives (1) uniformly on the
same test balls on a plateau.

## 4. Why this is a comparison for the two limits

The approximation has a bounded absolute weight (Comparison
(8)), a common strictly positive lower singular bound at
each cutoff and polynomial input bounds, all independent of
spectral multiplicities. It can also be obtained from finitely
many masses **independent of depth in number** for any fixed
list and tolerance exponent. For example replace $R/2$ as
the upper node by $a^\delta R/2$, with $\delta>0$, and scale
all nodes by the same amount. The weights are unchanged.
For $m$ displayed ordinary rows with the above caps and
additional coefficient cost at most $a^{-p}P_N$ the error
bound becomes
$$
        C_{m,h} P_N e^{m\sqrt{x_N}/2}
                  a^{\delta(h+1)-m/2-p}.
$$
Choose any fixed $h\ge1$ making the exponent larger than
the desired power. For the common schedule use Comparison
(7), which requires no such list-dependent choice. In neither
case is the full polynomial interpolated to its extensive
degree, and the input at zero is never a node.

There is a separate check for retained words. On an uncut
retained list, each massive node separately gives the same
limit by Positive (5), since such a list can be read on the
output. On an explicitly marked high pair, the difference
of the massive and massless entries costs at most
$2z\|r_i\|\|r_j\|/(ab)^2$ summed over heights, by subtracting
the constant term in (2). This tends to zero with any fixed
polynomial loss in $N$. Thus every node separately obeys
the retained grouped high and low conclusions by Positive
(1), (5), [Edges (6)](../overlap_window_edges_dec28.md)
and expansion of the remaining grouped low choices.
No claim for each individual node with arbitrary additional
measured insertions is needed.

For the entire physical family, apply (1) to the uncut
experiment and separately to each high pattern with the
other slots grouped. By [Fixed limit (1)](../overlap_joint_schedule_limits_dec26.md)
and Cuts (4), the uncut comparison tends to the actual
renormalized reading $\omega_d$ and each such marked
comparison tends to zero. The estimate (1) on arbitrary
joint subdivisions is the additional assertion here.
In particular it controls replacement inside the low window,
where a bound on the grouped integral by itself would say
nothing about the error on those subdivisions.

Take the finite requirements of Diagonal §2 on each plateau.
At fixed data through $s$ add the demand that the right side
of the integrated (1), summed over the same finite basis,
lists, sublists, degrees and periods, be at most $1/J$ at
plateau $J$. This is possible by Comparison (9) and the
uniform bounds above, including $b\ge1/J$ in (2).
There is no minimum distance between cells or heights.
Use the same recurring residue, delayed starts, fits,
period onsets, sewing errors and volume sequence of Diagonal
§§2–4. These are lower bounds on the choice of one candidate,
before selecting the next plateau. No change to the trajectory
or a second control on the plateau length is required.

With $\widehat\omega$ denoting the resulting comparison,
at each fixed $b>0$ both inner low limits are $\omega_d$
and both inner high limits are zero. Thus
$$
 \begin{aligned}
 \lim_{b\downarrow0}\lim_{N\to\infty}
       \widehat\omega^{\rm low}_{d,N}(b)
   &=\lim_{b\downarrow0}\lim_{N\to\infty}
       \omega^{\rm low}_{d,N}(b)=\omega_d,\\
 \lim_{b\downarrow0}\lim_{N\to\infty}
       \widehat\omega^{\rm high}_{d,N}(b)
   &=\lim_{b\downarrow0}\lim_{N\to\infty}
       \omega^{\rm high}_{d,N}(b)=0 .
 \end{aligned}                                                      \tag{4}
$$
Then take the prescribed volume limit of the same $\omega_d$.
The equality includes the nonzero reflected opposite-Weyl
reading in Physical §4. No vanishing absolute mass of the
entire low source, common limiting signed density for arbitrary
moving masks, filtered equivalence of every other microscopic
birth, reversed volume order, or mass gap follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
