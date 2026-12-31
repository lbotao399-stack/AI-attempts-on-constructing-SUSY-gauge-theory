# From bounds on fixed P readings to reconstruction

## 1. The two limits

We use the labels, supports, magnetic torus and ordinary mean of [Xi](../lattice_gap_dag_20261229/LatticeDag/Xi.lean). See the [periodic functional note](../mass_gap_20261227/gap_periodic_functional_dec27.md), lines 77–79 for the conclusion, 246–257 and 299–301 for the two limits, and 319–326 for translations. We discuss the sufficiency of an estimate. The interacting estimates in the note are outside this proof.

Fix the P period, a finite list of labels $V$ and compact support sets $K_j$ such that **all** tuples supported there are separated on the P torus. Write $D_j$ for the closed complex subspace of Schwartz tests supported in $K_j$, and $D=\prod_jD_j$. Write $\Lambda_{iN}$ for the actual normalized multilinear functional evaluated on the ordered list of labels and profiles, $i$ for the A period index and $N$ for the cutoff. For a finite set $s$ of Schwartz seminorm indices, let $p_s$ be the maximum and let $P_s(f)=\prod_jp_s(f_j)$. Our only boundedness input on this product is

$$
\forall f\in D\quad\exists C_f,i_f\quad
\forall i\ge i_f\quad\exists N_{if}\quad
\forall N\ge N_{if}\quad |\Lambda_{iN}(f)|\le C_f.
\tag{1}
$$

We prove that there are $A\ge0$, a finite $s$ and $i_0$ such that for each $i\ge i_0$ both statements hold.

1. For every $f\in D$ and $\eta>0$, eventually in $N$ we have $|\Lambda_{iN}(f)|\le A P_s(f)+\eta$.
2. There are $C_i\ge0$, a finite $t_i$ and $N_i$ such that for all $N\ge N_i$ and **all** $f\in D$ we have $|\Lambda_{iN}(f)|\le C_i P_{t_i}(f)$.

This is [`two_orders`](PeriodicTests/Scale.lean) applied in [`on_box`](PeriodicTests/Readings.lean). The second statement permits the order $t_i$ to vary. In the [earlier input](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/PLimits.lean) a single set of seminorms worked for both statements at every sufficiently large period.

## 2. Continuity at a fixed finite lattice

[Jets](PeriodicTests/Jets.lean) samples the derivatives in the union of the supports of the finitely many renormalizations of the labels at $(i,N)$. Use two sets of sites, the doubled magnetic lattice and the actual A lattice. Equality of these samples fixes the insertion on P **and** its subtracted A mean at zero mass. It therefore fixes the complete reading. Neither the number of samples nor the norm of this finite readout has to be bounded uniformly in the regulators.

The finite jet map $J$ is continuous and linear. [Finite](PeriodicTests/Finite.lean) splits it onto its image algebraically and extends the section linearly to the ambient sample space. If $R$ is that extension, $JRJ=J$. Replace every argument of $\Lambda_{iN}$ by $RJf_j$. The resulting multilinear map in the samples is continuous by finite dimensionality. Composing with $J$ proves continuity in the tests. This proof uses algebraic multilinearity from `multiP` and does not require independent samples or a continuous right inverse onto the entire sample space. The denominators are independent of the tests. Positivity becomes essential in the one-sided integral criterion below.

## 3. Obtaining the two estimates

First use the [fixed-period Baire argument](../lattice_gap_dag_20261229/LatticeDag/Witness/Baire.lean) and the scaling lemma from the same witness development. For every $f$, at all sufficiently large $i$, the readings of $f$ are bounded eventually in $N$. With the continuity just proved, [Inner](PeriodicTests/Inner.lean) gives statement 2 for all sufficiently large $i$. There is no common order in this step.

For the other direction of uniformity, define
$$
S_m=\{f\in D:\ \forall i\ge m,\ \text{eventually in }N,
                         |\Lambda_{iN}(f)|\le m\}.
$$
By (1) these sets cover $D$. The product is complete and has countably generated uniformity. Some $\overline{S_m}$ has nonempty interior. We have **not** assumed $S_m$ is closed.

Here is the [closure step](PeriodicTests/Closure.lean). Fix $i\ge m$ for which statement 2 holds. Expand $\Lambda_{iN}(x)$ at $y$, using $x_j=(x_j-y_j)+y_j$. For $N\ge N_i$ the difference from $\Lambda_{iN}(y)$ is bounded by
$$
C_i\sum_{\varnothing\ne J\subseteq\{1,\ldots,k\}}
  \prod_{j\in J}p_{t_i}(x_j-y_j)
  \prod_{j\notin J}p_{t_i}(y_j).
$$
For fixed $x$ this is continuous in $y$ and vanishes at $y=x$. Given $x\in\overline{S_m}$, first choose $y\in S_m$ making the displayed bound less than one. Only then take the cutoff tail for $y$. This proves $|\Lambda_{iN}(x)|\le m+1$ eventually in $N$. The approximation and cutoff can depend on $i,x$. [Outer](PeriodicTests/Outer.lean) retains the same set and the same bound for all sufficiently large $i$.

Choose an interior point $a$ of this closure. In a product neighborhood of zero every corner with entries $a_j$ or $a_j+f_j$ lies in the closure. The [alternating corner sum](PeriodicTests/Corners.lean) bounds $|\Lambda_{iN}(f)|$ eventually by $2^k(m+1)$, since only finitely many cutoff tails are intersected. Take a common neighborhood $p_s(f_j)<\delta$ with $\delta>0$. For a fixed $\epsilon>0$, rescale each argument by $\delta/(p_s(f_j)+\epsilon)$. We obtain eventually
$$
|\Lambda_{iN}(f)|\le 2^k(m+1)\delta^{-k}\prod_j(p_s(f_j)+\epsilon).
$$
Choose $\epsilon$ from $f,\eta$ **before** taking the tail. This proves statement 1, including zero seminorms and the empty product.

[Bound](PeriodicTests/Bound.lean) adds $(0,0)$ to $s$. A zero test kills the word. Otherwise the enlarged product is positive and serves as $\eta$, giving the bound with constant $A+1$. Conversely a single separated tuple supplies its own compact supports for `PeriodicBound`. Thus the original DAG bound with a test-dependent cutoff is equivalent to (1) on all separated words. Recovering only that DAG bound would leave the moving mesh tests to be justified.

### Why keep the two orders separate?

As a check on the quantifiers, consider the abstract one-slot family $f\mapsto\partial_1^i f(0)/(N+1)$ in a compact box containing a neighborhood of zero. It satisfies (1) and every fixed test tends to zero at each period. A fixed finite family of Schwartz seminorms of maximum derivative order $r$ cannot give statement 2 for $i>r$. At any fixed cutoff use $f(x)=\chi(x)e^{\mathrm{i}\lambda x_1}$ with $\chi=1$ near zero and supported in the box. The numerator grows like $\lambda^i$ and the seminorms grow at most like $(1+\lambda)^r$. This is a written example about continuous multilinear families only. It makes no claim of a counterexample on the gauge ensemble.

## 4. Three physical readings before division

Let $I_{iN}(l)$ be the original [magnetic integral](PeriodicTests/Numerator.lean) of the product of the centered fields in list order and $Z_{iN}$ the real part of the magnetic vacuum. The vacuum is real and the retained `TwistedPair` implies eventual positivity in the indicated order. In this range, for each complex $c$,
$$
\Re(c\Lambda_{iN})\le C
\quad\Longleftrightarrow\quad
\Re(cI_{iN})\le C Z_{iN}.
$$
No separate lower bound on $Z_{iN}$ is used. The actual **relative** estimate on the right is the remaining physical task. The empty-word norm is at most one even with Lean's convention for division by zero.

Take the three values $1,\mathrm{i},-(1+\mathrm{i})$. For $\Lambda=x+\mathrm{i}y$ the three inequalities give $x\le A$, $-y\le B$, $y-x\le C$. Hence $|\Lambda|\le 2(|A|+|B|+|C|)$. Intersecting the three eventual tails is valid. Conversely an absolute bound gives each upper bound. [Scalar](PeriodicTests/Scalar.lean) also proves stability under finite sums and fixed scalar factors.

For the [profile reduction](PeriodicTests/Profile.lean), enlarge the original supports inside the cube in such a way that different slots remain disjoint modulo the torus. This uses compact supports and openness of the torus separation relation. Within each chosen neighborhood pick a real nonnegative smooth cutoff $\chi$ equal to one near the support and let $M$ be the order-zero sup seminorm of $f$. Then
$$
f=(\Re f+M\chi)+\mathrm{i}(\Im f+M\chi)-(1+\mathrm{i})M\chi .
$$
All three profiles are real and nonnegative and are supported in that neighborhood. Each nonzero profile has strictly positive finite integral, so divide it by its own integral and place the scale in the coefficient. A zero slot contributes zero. [Cone](PeriodicTests/Cone.lean) and [Probability](PeriodicTests/Probability.lean) justify this on the original test space. Multilinearity requires at most $3^k$ ordered terms before label expansion.

Finally [Labels](PeriodicTests/Labels.lean) uses the **algebraic** complex span of the labels, so expansion of any one word still takes only finitely many terms. [Criterion](PeriodicTests/Criterion.lean) gives a single countable spanning set that works for every auxiliary functional of the programme. The probability profiles still range over all admissible tests. No uniform boundedness on a dense subset of profiles has been inferred.

## 5. Consumers and dependencies

[Selection](PeriodicTests/Selection.lean) first selects the ordinary tests by the #2463 windows argument, then the periodic tests on a further common pair of subsequences. The first estimate of Section 1 gives continuity on the cutoff limits uniformly over the surviving periods. The second permits convergence on arbitrary fixed profiles and mesh displacement at each fixed period. [Shift](PeriodicTests/Shift.lean) uses the original `TorusTranslation` and `FixedWords.window_shift`. The order in which the limits are taken is unchanged.

[Ordinary](PeriodicTests/Ordinary.lean) and [Programme](PeriodicTests/Programme.lean) assemble the ordinary and magnetic data using the unchanged projections of the remaining estimates. We use the witness arguments in [Tests](../lattice_gap_dag_20261229/LatticeDag/Witness/Tests.lean) and [Corr](../lattice_gap_dag_20261229/LatticeDag/Witness/Corr.lean), the selection and translation methods of [PLimits](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/PLimits.lean) and [PLocal](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/PLocal.lean), and the [fixed-word construction](../overlap_fixed_words_20261231). The construction roots use `LatticeGap.existence_with`. Only the final roots apply `LatticeGap.final_of_existence`. See [the receipt](RECEIPT.md) for the independent checks on the two groups of dependencies.
