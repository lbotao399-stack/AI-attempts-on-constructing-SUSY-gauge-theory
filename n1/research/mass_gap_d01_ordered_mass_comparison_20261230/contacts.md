# Two uniformity questions in the contact argument

The [review of #1992](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1992#issuecomment-8216569576)
asked how to replace the scalar at positive mass and how to
obtain the single constant in `ren_bound`. Both steps can
be made independently of the estimates of the integration
step.

## 1. From a provisional scalar to the required one

Write $A_m,B_m$ for plain and ordered readings with the
provisional and ordered subtractions at the prescribed mass.
Use $A_0,B_0$ for the corresponding reference readings.
All estimates here are uniform on a single class
[`Plain`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean) of words of length
at most $k$. Suppose

$$
 |A_m-B_m|,\quad |B_m-B_0|,\quad |B_0-A_0|\le e,\qquad
 |B_0|\le K\ \text{on words shorter than } k.
$$

By restriction to singleton words the displacement of the
plain subtraction is at most $3e$ for every participating
mark. Indeed it is exactly $A_m([p])-A_0([p])$ by
[`delta_tied`](Tied.lean). Deletion preserves all the test,
separation, label and interior conditions in
[`Classes`](Classes.lean). On shorter words, for $e\le1$,
the positive plain bound is $K+2$.

Let $d$ bound the scalar displacement. A hybrid word has a
changed prefix and an unchanged suffix. When the next
letter is changed the difference is its scalar displacement
times the reading with that letter deleted, with the
remaining letters in their original order. This is justified
for the true normalized functional in
[`Hybrid`](Hybrid.lean) and [`Scalars`](Scalars.lean).
For a uniform proper-subword bound $C$, the induction cost
satisfies

$$
 E_0=0,\qquad E_{j+1}=E_j+d(E_j+C),\qquad
 E_j=C((1+d)^j-1).
$$

The induction in [`perturb`](Telescoping.lean) uses only
proper subwords for $C$. In particular one does not need a
bound on the unsubtracted top word. Combined with the
provisional comparison, [`tie_class`](OneBox.lean) gives
the final contact error

$$
 (K+2)((1+3e)^k-1)+e.
$$

For each class first fix $K$, then choose $e$ and finally
take the maximum of the cutoff thresholds.
[`contact_massive`](UniformContact.lean) takes a maximum
of four derivative orders, allowing dependence on $k$ as
in the revised leaf. It does not promote that assertion to
a bound independent of $k$. The zero-mass contact input
still has the label-only order.

[`CoefficientInput.shorter`](Bridge.lean) supplies the needed
shorter-word bound from the original coefficient input.
[`PairedInput`](Paired.lean) supplies also the provisional
comparison when the difference has the [third budget](estimates.md).
[`Sources.plain`](Programme.lean) uses the ordered bridge to
give the required plain mass comparison.

## 2. One coefficient bound for all periods

The [lattice condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean) requires a constant
independent of both $i$ and $N$. Let $F_{iN}$ be the full
linear coefficient map. [`LocalBounds`](Period.lean) assumes
the dimension rule on a tail of each period and, for each
fixed period $i$, label $V\in\mathrm{Label.dim}(n)$, derivative
list $\gamma$, word $l$ and $\epsilon>0$, an eventual bound

$$
 |[l] F_{iN}(V)_\gamma|
 \le C_{i,n,V,\gamma,l,\epsilon}\,
 a_N^{-\epsilon-(n-2|\gamma|-\mathrm{wordWeight}(l))/2}.
$$

The threshold for the coefficient may depend on all these
parameters. For the dimension rule we require a common
threshold at each $i$ for the entire map. These are precisely
the hypotheses used in this construction.

* At period $i$ set $\epsilon_i=1/(i+1)$. Use each local
  estimate at $\epsilon_i/2$. Since $a_N\to0$, absorb its
  constant into $a_N^{-\epsilon_i/2}$ on a tail. See
  [`absorb`](Weights.lean).
* For $n\le i$ use finitely many generators of the whole
  label space at that degree. Include all lists
  $|\gamma|\le i$ and all words of weight at most $i$.
  [`eventually_active`](Threshold.lean) takes the finite
  intersection and includes $a_N\le1$ and the dimension
  rule. Increase the cutoff $T_i$ by any requested delay.
* Use the **entire** map $F_{iN}$ if $N\ge T_i$ and a given
  admissible map $S_{iN}$ otherwise. This preserves linearity,
  even when the same label belongs to many levels of the
  filtration. One need not make a choice of a level for
  each input label.
* For a fixed generator, pair of lists and $\epsilon>0$,
  all sufficiently large $i$ were covered with
  $\epsilon_i\le\epsilon$. For each of the finitely many
  smaller periods the given tail estimate plus a finite
  maximum controls all $N$. Combine these with the
  uniform bound of $S$ in [`delay_basis`](Delay.lean).
  [`uniform_span`](Span.lean) extends to every label by
  linearity and the triangle inequality.

Thus [`uniform_renormalization`](Assemble.lean) returns a
`Renormalization` and the exact tail equality of maps
at each period. Any finite number of maps can use a common
maximum of their thresholds by the same `assemble` lemma.
Initial segments need their own compatibility checks for
conditions imposed at **every** lattice. The conclusion alone
does not choose a physical fallback or verify covariance
and naming identities for it.
