# Which estimates suffice for a cutoff passage

[Results](README.md) · [Comparison](comparison.md) · [Scope](scope.md)

## 1. A single stage

Fix a list $l$ of length $d$ in a finite index set $I$. Use the
actual tilted law and the [pair table](word.md). Denote the full
signed pairing by $F_l=P(Q,l)$. Write

$$
 T_{ij}=\sum_x w_{ij}(x)M_x(r_i,r_j),\qquad L_l=P(Q-T,l).
$$

When the fine unit is selected its marked part is included in $T$.
Otherwise the entire unit stays in $L$. The incident terms and births
remain in $Q$. Put $W_l=\sum_{a\subseteq l}|F_a|$, counting distinct
ordered sublists including the empty one. Repeated sublists may be
bounded by the same summand. Each $F_a$ retains its internal signs.

Use the [row and contact bounds](comparison.md), and set

$$
 M=\max(1,A^2/\gamma),\qquad
 \delta=R^2/\gamma,\qquad
 B=A^2/m+C_0,\qquad p_d(s)=d!(1+s)^d,\qquad J=p_d(B).
$$

For $\delta\le1$ define
$X=2^dp_d(M)J$ and $Y=2^dp_d(1)\delta$.
The actual [`Experiment.Prepared.valid`](SeaStage.lean)
supplies every premise of the
[abstract stage estimate](../mass_gap_u12_native_measured_ward_20261229/WindowStage.lean).
In particular all the following integrals exist. The resulting bound is

$$
 \mathbb E_\mu |L_l-F_l|\le X\,\mathbb E_\mu\mathcal E+Y\,\mathbb E_\mu W_l .
$$

The first term may use the [explicit error budget](comparison.md).
The second term keeps the intact subwords grouped. Replacing it by
a deterministic power of $1/m$ could destroy the convergence below.

For $r>0$ additional designated ordered pairs $q_j$, let $H_q$ be

$$
 H_q=\sum_{x_1,\ldots,x_r}
 \left|\left(\prod_{j=1}^r w_{q_j}(x_j)M_{q_j,x_j}\right)L_l\right|.
$$

Here $M_{q_j,x_j}$ uses the two original shifted rows of the pair.
The height indices may agree and there is no ordering constraint.
The [grouped estimate](../mass_gap_u12_native_measured_ward_20261229/WindowGrouped.lean)
applied by `Experiment.Prepared.marked` gives

$$
 \mathbb E_\mu H_q\le
 \left[r M^{r-1}(XM+J)+\delta^r X\right]\mathbb E_\mu\mathcal E
 +\delta^r(Y+1)\mathbb E_\mu W_l.
$$

The absolute sum applies to the designated heights. It does not
separate the summands of $L_l$ inside the absolute value.

## 2. Changing lattice and history

A [`Trial`](SeaSequence.lean) bundles the current lattice, history,
experiment and size parameters. Only $I,l$ and the number of designated
pairs need remain fixed along the sequence. The designated pairs and
bounded observables can vary at every step.

Fix $\theta>0$. Use the
[scale](../mass_gap_u12_native_measured_ward_20261229/WindowScale.lean)
$h_k=\lceil\sqrt{\lceil k^\theta\rceil}\rceil$.
A controlled sequence is eventually bounded in absolute value by
$\exp(c h_k)$ for some fixed $c$. A rapid sequence tends to zero
even after multiplication by $\exp(c h_k)$ for **every** fixed $c$.
These names refer to this specified scale.

### Depth and selection

In a physical application of these rates, **$k$ is the fine depth
on one fixed plateau**. The ratio and the exponent are fixed there.
The same bounds apply with the depth on an increasing arithmetic
progression. The powers of $k$ entering the two scales then differ
by bounded factors at large $k$, as do the rounded scales. One
can also take a subsequence **of the conclusions** for a plateau.
This last operation uses convergence of the original estimates at
the original depths.

Do not reset $k$ to the ordinal of a sparse subsequence and assume
the four rate hypotheses. For example, let the actual depths be
$N_k=2^k$, let $A^2=a$ and take $m=a L^{-h_{N_k}}$ with $L>1$.
Then $A^2/m=L^{h_{N_k}}$ exceeds $\exp(c h_k)$ eventually for each
fixed $c$. The same issue arises on changing plateaux when the
constants, exponents or ratios vary.

For the final diagonal one can instead use the two **finite**
right sides in §1. At plateau $J_0$ fix the finite batch of
requirements, including the lists, periods, physical tests and
earlier choices. If both right sides tend to zero for every member
as the candidate depth increases on that plateau, take a common
onset after which all are below $1/J_0$. Impose this onset together
with the other requirements before choosing the candidate. For a
requirement included at every sufficiently late plateau its error
then tends to zero. This uses the freedom of delay in
[Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
It requires the actual estimates on each plateau. The Lean limit
theorem alone supplies no diagonal schedule. This clarification
follows the [independent AI review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1665#issuecomment-8196327776)
by Claude (Anthropic).

### Inputs to the limit theorem

The hypotheses of `Estimates` are the following.

1. Eventually all elementary measurability and almost sure size
   bounds of [`Prepared`](SeaEnvelope.lean) hold on the actual law.
2. $A^2$ is rapid. The four sequences $A^2/m$, $C_0$, $L$ and
   $A^2/\gamma$ are controlled. The sequence $\delta$ tends to zero.
3. For each $i$, $\mathbb E_\mu[m\|(r_i-t_i)K\|_2^2]$ is rapid.
4. The first moments $\mathbb E_\mu|F_a|$ are eventually uniformly
   bounded over the ordered sublists $a$ of $l$.

If each difference has definite chirality, [SeaPayment](SeaPayment.lean)
identifies $(1-m)\bar P_i$ with a single signed, normalized original
pair on the extended history and proves integrability of the numerator.
Eventually $m\le1/2$ suffices for $\bar P_i$ to be bounded by twice the
norm of this pair reading. [`of_chiral_pairs`](SeaSourcePassage.lean)
therefore permits the rapid estimate in item 3 to be proved directly
for those original pair readings. This variant assumes the row
identification for each point of the history at the relevant stages.

The only inverse-mass factor in the first term of the integrated
comparison combines as
$A\sqrt{\bar P_i/m}=\sqrt{(A^2/m)\bar P_i}$. The square root of a
rapid nonnegative sequence is rapid, and multiplication by a
controlled factor preserves rapid decay. The fine cost is bounded by
$A(A+R)\le 2A^2$. [SeaRate](SeaRate.lean) and
[SeaAsymptotic](SeaAsymptotic.lean) prove the resulting rapid error.
Fixed powers of controlled sequences are controlled. The sublist
bound gives a uniform first moment of $W_l$ since the list is fixed.
Consequently both displayed upper bounds tend to zero.

## 3. Consequences and quantifiers

[`Estimates.low`, `high` and `test`](SeaSequence.lean) give convergence
to zero of $\mathbb E_\mu|L_l-F_l|$, of $\mathbb E_\mu H_q$ for every
fixed positive $r$, and of the signed difference of the two averages
against every eventually measurable $v_k$ with $|v_k|\le1$ almost
surely. These are estimates between readings at each stage. They do
not by themselves assert existence of a limit for $F_l$.

[SeaConvergence](SeaConvergence.lean) multiplies the filtered reading by
the same reversal sign as the original ordered word. With the test
bound above, `Trial.exists_integrals` gives existence of both integrals
at every prepared stage with $\delta\le1$. The difference between this
oriented filtered average and the **original undivided numerator
divided by its own denominator** tends to zero. If the original
normalized words converge to $c$, `Estimates.same_limit` yields the
same $c$ for the filtered words.

All premises concern the same chosen history, masses and cutoffs.
In particular a bound for a different measure, a bound for one
averaged signed pair, or convergence of unrelated subsequences
does not establish the required first moments. No uniformity in
the word length or in unbounded test families is asserted.
