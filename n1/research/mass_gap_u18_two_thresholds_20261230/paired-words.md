# Testing transfer between the two lattices

[Contract](SectorGap/Contract.lean) · [Input](SectorGap/FitLattice.lean) ·
[Equivalence](SectorGap/FitExpansion.lean) ·
[Use in reconstruction](SectorGap/UVBuild.lean) · [Build status](replay.md)

The U16 question is whether a local field on the massless large lattice
A has the same field equations, derivative and short-distance expansion
on the periodic lattice P. The two laws can give very different
one-point functions. In particular the constant subtracted in the
P expansion must still be measured on A.

The proposed exchange is `Fit.paired_iff`. Under the hypotheses listed
in §5, `WordInputs.paired` replaces the three previous theory inputs
`Xi.NullInP`, `Split.PeriodicDerivative` and `Xi.SameExpansion`.
It uses actual values of `corr0 X` on A and `X.corr` on P, the
prescribed labels and the two geometries. The labels can be selected
without a map from the labels to a continuum theory.

**What remains open.** These are tests on the interacting laws. The
number of comparisons in a test is bounded. One still needs estimates
for arbitrarily fine cutoffs, all selections, all required weights and
all admissible test functions. The field count uses the short-distance
frame. The operator expansion bound required for the ring argument
also remains open.

## 1. Quantifiers and the common columns

Write $s$ for a selection in the sense of the
[original nodes](../lattice_gap_statement_20261229/LatticeGap/Nodes.lean).
The physical indices in this section are $(s.p(i),s.c(N))$. The tail
filter is eventually in $i$, then eventually in $N$ for that $i$.
For a predicate $H(i,N)$, its [finite cover](SectorGap/FiniteCover.lean)
means that for every strictly increasing list of periods $p$ there is
a finite initial segment of $p$ such that for all sufficiently large
$N$, some period in the segment works at $N$. The successful period
may vary with $N$. Equivalently, in every pair of increasing
subsequences the predicate holds frequently in the outer index and
then frequently in the inner index.

Write $V_n$ for `Label.dim n`, $m_n$ for its complex dimension and
$d_n$ for `FreeModel.dimF n`. Weights are in half units.
A front $g$ consists of a test function and a following list of
spectators, separated on A. Let $A(g,v)$ be the A word with $v$
inserted at the front. A slot $p$ has a preceding list, a test function
and a following list, separated on P. Write $P(p,v)$ for the P word
with that insertion. Both abbreviations suppress the two physical
indices. Differentiating a front or a slot differentiates just its
displayed test function.

For each $s$ choose a schedule of [tables](SectorGap/WordTests.lean),
one per $n$. At weight $n$, choose $d_n$ fronts $g_k$, columns
$x_k\in V_n$ and $m_n-d_n$ extra columns $y_j\in V_n$. Together the
two lists of columns must span $V_n$. Require

$$
A(g_k,x_j)\longrightarrow\delta_{kj}.
$$

The tables are fixed before choosing any slot, error tolerance, pair
of subsequences, dilation profiles or spectators for the expansion.
A different schedule is allowed for a different $s$. The same
columns serve in §§2 and 3.

The [existence argument](SectorGap/WordChart.lean) uses the
separating property of A. At the limit, the common kernel of the
front measurements on $V_n$ is exactly the kernel of the reconstructed
reading. By the frame at scale zero in its discrete index, that kernel
has dimension $m_n-d_n$. The [rank lemma](SectorGap/WordBasis.lean)
extracts $d_n$ actual fronts. Their evaluation map is onto, so the
standard coordinate vectors have lifts $x_j$. A basis of its kernel
completes the table. The supplier can use any spanning completion
with the displayed calibration.

## 2. Ordinary words and derivatives

Use primes for the table at $n+2$. At one pair of physical indices
form

$$
\begin{aligned}
b_j &= P(p,y_j)-\sum_k P(p,x_k) A(g_k,y_j),\\
b_{\mu j} &= P(\partial_\mu p,x_j)
 -\sum_k P(p,x'_k) A(\partial_\mu g'_k,x_j).
\end{aligned}
$$

For each $s,n,p$ and $\epsilon>0$, require a finite cover where
$\sum_j |b_j|+\sum_{\mu,j}|b_{\mu j}|<\epsilon$. This is
**$m_n-d_n+4d_n$ complex errors**. These formulas need no choice of
a lattice label for an interacting derivative. At $d_n=0$ the
ordinary test is still required.

[Why the ordinary list suffices](SectorGap/WordInterpolation.lean).
On any rectangle where the words converge, calibration gives exact
interpolation on the $x_j$. By linearity, testing the $y_j$ as
well gives interpolation on $V_n$. Its right side kills every
A-null label. Conversely, subtracting the interpolant from a label
leaves a vector in the kernel of the front measurements. The rank
argument identifies this kernel with the kernel of the reconstructed
reading. So a periodic functional that kills this kernel passes all
ordinary tests.

[Why the derivative list suffices](SectorGap/WordDescent.lean).
Use ordinary interpolation twice, for the differentiated slot at
$n$ and for the undifferentiated slot at $n+2$. Integration by parts
on **A** identifies the second sum with minus the reading of the
derivative field on P. The proposed derivative identity already
vanishes on the kernel because the reconstructed derivative respects
that kernel. Testing the $d_n$ columns therefore suffices. This also
explains why the extra columns at the upper level cannot be discarded.

The [cover argument](SectorGap/WordCover.lean) takes the limit of
the sum of nonnegative errors. A positive limit would violate the
cover at half that value. In the reverse direction every thinning
of $s$ can be thinned again to get simultaneous word convergence.
The time-ordered Schwinger functions of $s$ are preserved. The tests
then follow from the zero limits by recurrence. This gives
[`Handoff.joint_iff`](SectorGap/WordTransfer.lean).

## 3. The common expansion

After fixing the tables, choose any strictly increasing $u,v$ for
which all separated A and P words converge numerically as in
`Xi.Converges`. Use physical indices
$(s.p(u(i)),s.c(v(N)))$ in this section. A single positive sequence
$r_j\to0$ must work for the following tests.

* Take weights $n,m,q$ with $n+m+q$ even. Take raw labels $V,W$ in
  $V_n,V_m$, each of definite fermion parity. Projection by
  $(1\pm\mathrm{lpar})/2$ preserves the weight bound and suffices
  to lift any required homogeneous field.
* Take the profiles $\chi_1,\chi_2,\psi$ from
  [`CommonExpansion`](../lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean).
  The first two are separated, the third is compactly supported,
  radial and of integral one. Put
  $\alpha=(q+2-n-m)/2-1/10$.
* A spectator $S$ specifies the law $G$ (A or P), a separated word
  $l$ and a compact set $K$ of centers disjoint from its supports.
  For P the set is in its cube and must avoid all translates of
  the supports by periods.

For these data give a finite radius $R_j>0$ for each scale, and
one constant $C_S>0$ and starting index $j_S$ for each spectator.
The radius may grow arbitrarily with $j$. The rows at scale $j$
can involve either law. A row uses $j\ge j_S$, $z\in K$, and the three scaled
profiles $h_1,h_2,e$ at $(r_j,z)$. Include only rows for which the
pair alone is separated on A, and the pair with $l$ and the field
with $l$ are separated under $G$. The
[support argument](SectorGap/FitScale.lean) proves this eventually
for every $z\in K$ with the same starting index. It controls
nonzero periodic translates by the relative displacement of the pair.

With $x_k$ the columns at weight $q$, compute on each lattice box

$$
\begin{aligned}
B &= G((V,h_1),(W,h_2),l)
   - A((V,h_1),(W,h_2))\,G(l),\\
M_k &= G((x_k,e),l).
\end{aligned}
$$

Write $d=d_q$ and $t_S=C_S\,r_j^\alpha>0$. Normalize each
measured row to $(b,m)=(B/t_S,R_j M/t_S)$ and add the $d$ coordinate
rows $(0,e_k)$, where $e_k$ is the $k$-th unit row. Both the radius
and the spectator tolerances enter the comparison this way.

Take **any $d+1$ rows** in this augmented family, with repeats
allowed. Use the first $d$ rows $(b_i,m_i)$ for a square matrix
$H$ with rows $m_i$, and denote the last by $(b,m)$. Put
$\Delta=\det H$ and let $\lambda_i$ be the determinant after
replacing row $i$ of $H$ by $m$. For each $\epsilon>0$ require
a finite cover of boxes on which the following one real inequality
holds.

$$
\left|\Delta b-\sum_i\lambda_i b_i\right|
\le |\Delta|+\sum_i|\lambda_i|+\epsilon .
$$

[This is the expansion test](SectorGap/FitDetRows.lean). It uses
ordinary complex products, and it applies even when $\Delta=0$.
There is no division by a measured determinant. When $d=0$ the
empty determinant is one and the test reads $|b|\le1+\epsilon$.
With no active spectators the coordinate rows pass identically.

## 4. Why a single field follows

**From the scalar test to a bounded fit.** At each fixed scale
every row converges. [Continuity and recurrence](SectorGap/FitScreen.lean)
give the displayed inequality on the limiting rows with zero slack.
For any finite set of active spectators and centers retain their
rows and all coordinate rows. Among ordered $d$-tuples choose one
maximizing $|\Delta|$. [The maximum](SectorGap/FitMax.lean) is at
least one by the coordinate rows. Each replacement satisfies
$|\lambda_i|\le|\Delta|$. Solve $Hv=(b_i)_i$ for this tuple.
The [transposed Cramer identity](SectorGap/FitMinor.lean) gives

$$
\sum_i\lambda_i(m_i v)=\Delta(m v).
$$

It follows that $|b-m v|\le d+1$ for every row of the finite
system. This includes the coordinate rows. Thus $c=R_j v$ has
norm at most $(d+1)R_j$ and each unscaled residual has modulus
at most $(d+1)C_S\,r_j^\alpha$. The loss is independent of $j$,
the centers and the number of spectators. All these constants are
existential in the expansion, so its exponent is unchanged.

Conversely, a vector satisfying the original radius and error
bounds gives the scalar inequality at zero slack by the same
identity and the triangle inequality, even for a singular $H$.
One can always enlarge zero or signed constants first to get
strictly positive scales. [The two conditions](SectorGap/FitDetRows.lean)
are equivalent with the constants quantified as above.

**Holding the constants fixed.** An intermediate
[criterion](SectorGap/FitRows.lean) asks for a bounded fit on
each family of at most $2d+1$ measured rows. On a finite cover of
boxes, one complex vector $c$ must satisfy
$\|c\|_\infty\le R_j$ and $|B-Mc|\le C_S\,r_j^\alpha+\epsilon$
for every row of that family. The vector can vary with the family,
tolerance, period and cutoff. The preceding argument supplies this
condition at the enlarged constants. The proof then proceeds in
four steps.

1. [Compact projection](SectorGap/FitChoice.lean) gives a closed
   feasibility condition for each finite family because the
   coefficients stay in a fixed compact ball at that scale. A
   cover suffices to pass to the limit of the measured data for
   each positive tolerance. A second application at tolerance zero
   gives a fit in the same ball.
2. [Helly's theorem](SectorGap/FitHelly.lean) applies over the reals.
   Each row cuts out the preimage of a closed disk under a linear
   map, intersected with the common ball. The real dimension of
   $\mathbb C^{d_q}$ is $2d_q$. Testing up to $2d_q+1$ rows therefore
   gives one vector $c_j$ for **all** active rows. With no active
   rows one can use zero. With no columns a single failed row
   suffices to obstruct the fit.
3. [Lifting the fit](SectorGap/FitValue.lean) uses linearity only
   inside separated words. The reconstructed reading of
   $\sum_k c_{jk} x_k$ is the required $D_j$ of weight at most $q$.
   The same $D_j$ works for the two
   [branches](SectorGap/FitBranches.lean) and all centers. The
   formula for $B$ preserves the common number as well.
4. Conversely, if the common expansion holds, express its $D_j$
   in the calibrated columns and use the resulting coefficient
   norm as $R_j$. The scaled functions are unique, so one choice
   for every center and scale is enough to get the spectator
   constants and starting indices. The finite tests follow by
   convergence using those very coefficients.

[Exact regression examples](check_paired.py) include three closed
unit disks centered at $1,-1,3i/2$. Each pair admits its midpoint.
The first two meet only at zero, which fails the third inequality.
At $d_q=1$ two-row testing can therefore miss an obstruction at
fixed constants. The same example passes the determinant test and
has a joint fit at twice the error budget. Even two centers $1,-1$
can cost the full factor two when interpolating at a maximizing
row. The tests also exercise singular and repeated rows, a zero
dimensional fit and complex phases in two dimensions.
The equations $c_N/N=1$ also show why one needs control of the
coefficient norm at a fixed scale. With no such control every finite
equation has a solution, whereas the limiting equation reads $0=1$.
These are tests of the logic, separate from the physical estimates.

## 5. Scope of the equivalence

[`Fit.paired_iff`](SectorGap/FitExpansion.lean) uses
`LatticeFacts`, `ClosedLeaves`, `Chosen`, `SeparatedWords`,
`MassZero`, the short-distance frame, zero vacuum energy,
`PeriodicLimits` and `ParityOfLabels`. The proof of
[`UV.part_of_facts`](SectorGap/UVBuild.lean) makes the exchange after
these inputs are available. In particular the [periodic word
test](period-words.md) is used first for numerical extraction.
The old `SameExpansion` quantifies over putative limit functionals,
even if only mass-zero A convergence has been specified. For those
functionals the proof refines their rectangle once more. The
separated values are unchanged, and the refined rectangle has
the required numerical convergence.

The input `Fit.Paired` does not use the auxiliary theory assigned
to `P.limit`. The main argument can therefore replace it by the
actual reconstructed mixtures. The [replay checks](replay.md)
inspect this dependency boundary separately from the implication.
