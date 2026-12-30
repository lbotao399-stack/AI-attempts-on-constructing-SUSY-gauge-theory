# U16 on each fixed periodic word

Can one make the [periodic selection and translation argument](../lattice_gap_dag_20261229/LatticeDag/Split/Fields/PLimits.lean)
without asking for any derivative order, or a common cutoff over a
set of functions? Yes, provided **every** fixed separated word
obeys the following estimate. Throughout, $i$ is the period index on
A and $N$ is the inner cutoff. P is still the original short magnetic
geometry at that cutoff. The period of A enters the parameters,
renormalization and centering used in P.

For a word $l$ separated as in `SepP`, write $F_{iN}(l)=X.\mathrm{corr}(i,N,l)$.
The condition `PeriodBaire.Fixed` is

$$
 \tag{1}
 \forall l\quad\exists C_l,\ i_l\quad
 \forall i\ge i_l\quad\exists N_{i,l}\quad
 \forall N\ge N_{i,l}\qquad |F_{iN}(l)|\le C_l.
$$

The **same $C_l$** works at every sufficiently large period. The class
of words includes the empty word. Separation, support and the
identification of the label and its centering have their original
meanings. There is no absolute value inside the gauge integral.

* (1) is equivalent to `LatticeDag.Xi.PeriodicBound`, which gives a
  common period threshold and a common distributional order on
  each admissible support box.
* (1) also gives enough control before the inner limit to extract a
  single subsequence for **all** the words of P and to pass mesh
  translations to real translations. For the combined subsequence
  the original bounds on A are still used.
* The [contract](SectorGap/Contract.lean) can test (1) by the signs of
  finite sums of moments. A single countable set of labels works
  for every programme. No countability restriction is imposed on
  the test functions in (1).

These are conditional results. In particular the finite sums below
are exact integrals of the interacting law at a reference coupling.
Their signs still have to be proved. The [joint word tests](paired-words.md)
address the derivative and null-field identifications and common expansion.
See [the verification record](replay.md) for the status in Lean.

## 1. The four signs

Let $O_{iN}$ be the product of smeared fields of $l$, **before**
the expectation on P. Let $Z>0$ be the real vacuum integral.
Given $R$ and $a\in\{1,-1,\mathrm i,-\mathrm i\}$, use the insertion

$$
 H_a=R\,1+aO_{iN}.
$$

Its integral has real part $Z(R+\operatorname{Re}(a F_{iN}(l)))$.
This is linearity of the actual finite magnetic expectation,
including the contact from A. Thus all four real parts are strictly
positive exactly when both $|\operatorname{Re} F|<R$ and
$|\operatorname{Im} F|<R$. A bound $C$ in (1) permits $R=C+1$.
The four tests conversely give $|F|\le 2R$.

Use [the plaquette lists](plaquette-moments.md) at gauge coupling
zero. For each $a$, let $w_a$ be the **real** reference density of
$H_a$ including the Berezin integral. With $D$ the target integral
and $Q_r$ the indicated finite sum, it suffices to check

$$
 \tag{2}
 \exists\,0<r\le1,\qquad Q_r(w_a)-r Q_r(|w_a|)>0.
$$

This is equivalent to $D(w_a)>0$. In fact the left side of the
strict inequality lies in $[D(w_a)-2rD(|w_a|),D(w_a)]$. For the
converse choose $r=\min(1,D(w_a)/(4(D(|w_a|)+1)))$. This choice
proves existence, and is not needed to **check** (2). Only the two
lists for the proposed $r$ are needed. The four choices of $r$ may
differ. The common radius bound $R$ precedes both period and cutoff
tails. This bound is allowed to depend on the fixed word.

The label space is spanned over $\mathbb C$ by one countable set $G$
by `LatticeDag.Split.label_dense`. Use words of labels in $G$ first.
The pointwise bound is stable under finite sums and complex multiples
in each slot by multilinearity and intersection of finitely many
tails. This proves the equivalence for any such $G$. See
[PeriodSigns](SectorGap/PeriodSigns.lean),
[PeriodMoments](SectorGap/PeriodMoments.lean) and
[PeriodWords](SectorGap/PeriodWords.lean).

## 2. Uniformity in the outer period

Fix $k$ labels and compact sets $K_j$ supporting only separated
tuples. Let $D_j$ be the closed subspace of Schwartz tests supported
in $K_j$ and $Y=\prod_{j=1}^k D_j$. This is a complete metrizable
topological vector space. For $f\in Y$ write $F_{iN}(f)$ for the
resulting multilinear form.

Each $F_{iN}$ is continuous. At fixed $i,N$ record the values of
the finitely many derivatives needed by the renormalization on
**both** grids. They give a continuous linear map into a finite
dimensional space. Its kernel is invisible to the field on P and
to the centering on A. Choose a linear section on its range and
extend linearly to that finite space. Composing the multilinear form
with this section in each slot gives a multilinear polynomial on
the arrays. Composing back with the sampling maps recovers the
original form. This argument needs no continuity assumption on the
section. See [PeriodSamples](SectorGap/PeriodSamples.lean).

Put
$$
 S_m=\{f\in Y\mid
  \forall i\ge m\ \exists p\ \forall N\ge p,\ |F_{iN}(f)|\le m\}.
$$
These sets are Borel by continuity and the countable quantifiers.
Their union is $Y$ by (1). Replace each by an open set $O_m$ equal
to it outside a meagre set. Some $O_m$ contains a point $x$.
Choose a neighborhood $U$ of zero with $x+U\subset O_m$.

Here is the reason that no common threshold on $N$ is needed.
Take **any finite list** $g_a\in U$. For all $y$ in a neighborhood
of $x$ the points $y+g_a$ lie in $O_m$ simultaneously. The
exceptions to $O_m=S_m$ pulled back by those finitely many translations
form a meagre set. By Baire one can choose $y$ there with
$y+g_a\in S_m$ for every $a$.

Now take $f$ small enough that all $2^k$ coordinate masks $f_S$
lie in $U$. Here $f_S$ agrees with $f$ on $S$ and vanishes elsewhere.
Use the finite list of these masks. Multilinearity gives

$$
 F_{iN}(f)=
 \sum_{S\subseteq\{1,\ldots,k\}}(-1)^{k-|S|}
 F_{iN}(y+f_S).
$$

For every $i\ge m$ take the largest of the finitely many thresholds
on $N$ for those corners. The result is $|F_{iN}(f)|\le2^k m$
on the tail. Both $y$ and the threshold can depend on the tuple.

A product of seminorm balls $p_s(f_j)<\delta$ suffices for the mask
condition. Here $p_s$ is the maximum over a finite list of Schwartz
seminorms. Scale the $j$-th argument by
$\delta/(p_s(f_j)+\epsilon)$ and then use any requested slack $\eta>0$.
This yields, for all $i\ge m$ and all $f\in Y$,

$$
 \tag{3}
 \forall\eta>0\quad\forall N\text{ sufficiently large for }i,f,\eta,
 \qquad |F_{iN}(f)|\le A\prod_j p_s(f_j)+\eta,
 \quad A=2^k m\delta^{-k}.
$$

Adjoining the zero-order seminorm and increasing $A$ by one pays
for $\eta$ when the product is positive. A zero factor means a
zero test, for which the form vanishes. This gives `PeriodicBound`.
The reverse implication takes $K_j=\operatorname{supp} f_j$.
See [PeriodBaire](SectorGap/PeriodBaire.lean),
[PeriodScale](SectorGap/PeriodScale.lean) and
[PeriodBound](SectorGap/PeriodBound.lean).

## 3. Uniformity for the inner cutoff

Apply the existing [first Baire argument](../lattice_gap_dag_20261229/LatticeDag/Witness/Baire.lean)
and [homogeneity](../lattice_gap_dag_20261229/LatticeDag/Witness/Tests.lean)
to the same forms. For all sufficiently large $i$ there exist
$C_i,t_i,N_i$ with

$$
 \tag{4}
 \forall N\ge N_i\ \forall f\in Y,\qquad
 |F_{iN}(f)|\le C_i\prod_j p_{t_i}(f_j).
$$

Here $t_i$ can depend on $i$. This is the one change in the
[estimate for a box](SectorGap/PeriodBoxes.lean) from
`LatticeDag.Split.Bound`. In the [extraction](SectorGap/PeriodSelection.lean)
the first diagonal is over countably many periods, support boxes,
labels and dense test families. At each fixed large period (4)
extends convergence to all tests in that box. The fixed countable
families approximate in **every** Schwartz seminorm, so the varying
$t_i$ is harmless. The limiting multilinear forms satisfy the common
bound in (3) with $\eta$ removed. Use that common bound in the second
diagonal over periods. The original argument for A can be applied
first, since a further subsequence preserves its convergence.

The [mesh translation argument](SectorGap/PeriodShift.lean) uses (4)
only at a fixed period. The translated tests converge in every
Schwartz seminorm as the grid shift tends to the requested vector.
The passage to translated words is therefore valid for the same
indices. The derivative identification uses the additional joint test.
These adaptations use the arguments of Claude under Hope7Happiness
from the pinned `LatticeDag.Split.Fields` files.

## 4. Why the two orders matter

Even for linear forms made of finite mesh samples one cannot
generally recover (4) with a fixed derivative order. In one coordinate
let
$$
 F_{iN}(f)=N^{i-1}\sum_{j=0}^i (-1)^{i-j}\binom ij f(j/N),
 \qquad i,N\ge1.
$$
For each fixed $i,f$ the iterated fundamental theorem of calculus
bounds the magnitude by $\|f^{(i)}\|_\infty/N$. This gives (1)
with $C_f=1$. Suppose a fixed finite set of seminorms of maximum
derivative order $m$ worked in (4). Fix $i>m+1$. Use
$f_N(x)=N^{-m}\chi(x)\exp(\pi\mathrm iNx)$ with a fixed smooth
compact cutoff $\chi=1$ near zero. All those seminorms stay bounded.
For large $N$ the magnitude of the reading is exactly
$2^i N^{i-m-1}$, a contradiction. The same example in a chart in
four dimensions uses a fixed transverse bump equal to one at the origin.
This is a counterexample about bounds for general sampled functionals.
It makes no assertion that the magnetic law exhibits this growth.

A second caution concerns density. On the space of rapidly decreasing
sequences, $x\mapsto 2^N x_N$ eventually vanishes on every member of
the dense set of finitely supported sequences. It diverges on
$x_N=2^{-N/2}$. The countable *algebraic span* used for labels and
the countable *topologically dense* family used after (4) have
different roles.
