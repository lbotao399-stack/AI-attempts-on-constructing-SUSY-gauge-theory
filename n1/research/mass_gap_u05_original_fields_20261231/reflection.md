# From the lattice form to all five reflection clauses

## Where the order of limits enters

Fix a finite list of positive words. Their test functions have
compact supports above the reflection plane. There are a common
positive collar and an interior margin on all sufficiently long
periods. The finite set of labels is unchanged by moving any of
the functions in time.

For each finite alphabet $A$ the order in
[`FiniteTail`](Period.lean) is

$$
  \forall^{\rm ev} i\quad
  \forall \mu,\delta,k,W,c,\eta\quad
  \forall^{\rm ev} N .
$$

Here $\delta,\eta>0$, $W$ is a family of $k$ words in $A$
satisfying the [interior and separation conditions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cf6efd992e2359cfacaa5e1f30ec09fb3e99fea3/n1/research/mass_gap_u05_paired_words_20261230/Strict.lean#L18-L20),
and $c\in\mathbb C^k$. The quadratic form is within $\eta$ of a
nonnegative real. The cutoff threshold can depend on all preceding
choices. The period threshold is fixed before $W,c,\eta$. It can
depend on $A$.

For a selected pair of index maps and a **fixed** family,
[TwoLimits.lean](TwoLimits.lean) takes the cutoff limit of the
finitely many entries at a fixed period and then the period limit.
A positive Hermitian form results. [Reality.lean](Reality.lean)
uses the empty word, conjugate symmetry and a time shift to treat
arbitrary ordered words. In particular there is no restriction to
even observables in the final form.

## How to control every positive time

For a positive word $w$, let $w_s$ denote its forward translate.
Write $K(u,v)$ for the ordinary expectation on the reflected
first argument followed by the second, and let
$F(s)=\mathrm{Re}\,K(w_s,w_s)$. Here the massless prescription
uses its actual means. On the mesh $s=r+j a_0$, the two words at
$s-a_0,s+a_0$ and coefficients $1,-1$ give

$$
  2F(s)\le F(s-a_0)+F(s+a_0)+\eta .
$$

Both off-diagonal entries become the same middle value by
opposite grid translations. For a mesh of length $J$
[`plain_mesh`](Segments.lean) bounds each entry by the larger
endpoint plus $\eta J^2$. The finite set of shifts uses the same
alphabet. At each admissible $i$ choose $\eta$ **after** finding
$J$, then take $N$ large enough for that mesh.

The second endpoint moves with the period. Let the half-period
be $(J+q)a_0$, with $q$ fixed to accommodate the support radius
and $0\le r\le a_0$. Each block can be moved by half the period
in the opposite direction. For a lattice shift $d$, the second
shift differs by one full period. With the box hypotheses of
[`period_swap`](Exchange.lean) the identity is

$$
 C\bigl((T_d u)\,(T_{d+L}v)\bigr)= C(vu),
$$

where $L$ is the number of sites along the period.
[Products.lean](Products.lean) and [Translations.lean](Translations.lean)
supply the ordinary fields in the
[antiperiodic seam identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/seam.md). Both the signs
and the order on the right matter. Taking $d=-L/2$ gives
[`ordinary_endpoint`](Endpoint.lean) with the reversed blocks
at distance $q a_0-r$. This distance lies in a **fixed**
compact interval.

[Diagonal.lean](Diagonal.lean) now compares three fixed words
before passing to the limits. Compactness and the point clauses
bound both endpoint intervals. A two-by-two Gram matrix of $w$
and $w_t$ turns the diagonal bound into a bound on
$|K(w,w_t)|$ for every $t\ge 0$.

## Adjoint

The argument first treats the literal label reflection. The parity
consequence of the rotation clause and agreement of the adjoint
modulo null labels give the [descent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/descent.md).
[`ReadsPlain.modulo`](Reflection.lean) therefore proves the
[full target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L153-L160).
The five conclusions are positivity, reality, the uniform
forward-time bound, stability of the null space under the adjoint,
and the square of the adjoint modulo null labels.
