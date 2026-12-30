# Extending the countable diagonal to every ordered test

Write $X_{iN}(V,f)$ for `R.corr i N V f`. All arrays below refer to
this fixed trajectory and fixed renormalization. The goal is one
increasing cutoff map $c$ and one increasing period map $p$ for
the iterated limit
$$
 \lim_{i\to\infty}\lim_{N\to\infty}
 X_{p(i),c(N)}(V,f).
$$
There is no assertion about $X_{p(i),c(i)}$.

## 1. The physical correlation is linear in each label and subtracts in each test

The free algebra is useful here because its product records order.
[CommonTerms](CommonTerms.lean) represents a link-dependent element
by a finite sum of constant words times continuous scalar coefficients.
This representation is stable under multiplication, with the words
in their original order.

[CommonCoefficients](CommonCoefficients.lean) starts with the U01
continuity of the actual clover, adjoint matrices and spin shifts.
Induction handles the full lists of covariant differences, then
free-algebra induction handles each polynomial.
[CommonSmear](CommonSmear.lean) keeps the finite support of the
renormalization map, using the sum identities on finitely supported
functions even when the supports change. Iterated derivative profiles
subtract pointwise.

[CommonWords](CommonWords.lean) proves continuity *after* weighting
each constant word by the gauge density. It uses the admitted Wilson
bound and the U01 extension of the weighted word. A finite expansion
therefore gives an integrable numerator on compact link space with
its original product Haar law. This justifies adding the integrals
before dividing by the common scalar denominator. The linearity
identities themselves use no lower bound on that denominator.
Physical nonvanishing is a separate node.

[CommonFields](CommonFields.lean), [CommonProducts](CommonProducts.lean)
and [CommonCorr](CommonCorr.lean) apply these results to the centered
fields. The noncommutative multilinear product puts the changing
factor in its original slot. In particular the subtraction identity is
$$
 X(V,f)-X(V,f[j\gets g])=X(V,f[j\gets f_j-g]).
$$
It also holds when the test vanishes or the two insertions coincide.
No division by a test norm is used.

## 2. A countable cover compatible with subtraction

For each ordered pair $i<j$ use two rational cuts $r_{ij}<s_{ij}$
between the two supports, with the first support to the left of
$r_{ij}$ and the second to the right of $s_{ij}$. The coordinate here
is Euclidean time $x_0$ in the proposed statement. If one support is
empty, only the other inequality needs to be arranged. Enclose all
supports in one ball of integer radius.

The intersection of the closed ball with all applicable half-spaces
gives a compact set $K_j$ at each position. These choices are countable
at each arity. There is one positive separation for the whole cell,
obtained by taking the minimum of finitely many positive distances.
At arity zero any positive separation works.
[CommonRegions](CommonRegions.lean) proves this cover. For all tuples
in a cell the same radius and separation can be used in the bound,
including after subtraction within a slot.

## 3. Countable samples inside each allowed support

Fix such a compact set $K$. For any Schwartz function supported there,
form the map
$$
 f\ \longmapsto\
 \left(x\longmapsto\|x\|^a\,\partial^b f(x)\big|_K\right)_{a,b\in\mathbb N}
$$
into a countable product of spaces of continuous maps. The derivative
is the real Fréchet derivative with its full multilinear norm.
Its target is finite dimensional by induction using currying. Each
continuous-map space is second countable for the compact-open topology,
which here is the topology of uniform convergence.

Select a countable dense sequence **in the image**, and choose a
preimage for each sample. All its members have the required support.
Outside $K$ every derivative of a difference vanishes by the
topological support lemma. Inside $K$ the sup norm bounds the
corresponding Schwartz seminorm. The same sequence therefore suffices
for every finite supremum of those seminorms.
See [CommonJet](CommonJet.lean) and [CommonSamples](CommonSamples.lean).

## 4. One selection for the entire family

For a countable set of arrays, take the countable product of their
indices, rational cells and tuples of samples at the relevant arity.
[CommonDiagonal](CommonDiagonal.lean) applies the original U05
subsequence theorem only on coordinates that are eventually bounded.
On these coordinates the auxiliary truncation is eventually absent,
even when there is no common starting cutoff. No claim is made about
other coordinates.

Suppose on one cell the tail satisfies
$$
 |X_n(f)|\le C\prod_i q(f_i),\qquad
 q=\sup_{(a,b)\in s}q_{a,b}
$$
for the same $C,s$ and all tests in that cell. To replace one sample
by $f_j$, choose a sample $u$ at position $j$ so
$$
 q(f_j-u)<\frac{\eta}{1+|C\prod_{i\ne j} q(f_i)|}.
$$
The subtraction identity makes the error less than $\eta$ throughout
the tail. Cauchy convergence follows by three errors of size less than
$\eta$. Induction over the finite set of free slots gives convergence
for all tuples. This works even for the zero seminorm.
[CommonExtend](CommonExtend.lean) and [CommonFamily](CommonFamily.lean)
also pass the subtraction identity and bound to an existing limit.

[CommonLabels](CommonLabels.lean) uses the bounded-dimension lemma
of the draft to express the label space as the span of countably
many labels. At fixed arity the tuples of these labels are countable.
[CommonSpan](CommonSpan.lean) extends linear convergence properties
to their entire complex span. This is algebraic and needs no
continuity in the label. In particular the existence of iterated
limits is stable under finite sums and scalar multiples. Intersecting
finitely many eventual period tails suffices.

## 5. The two statements have different onsets

[CommonScheme](CommonScheme.lean) and [CommonPair](CommonPair.lean)
use the countable selection twice.

1. Index by period, arity, spanning labels and support cell, and
   select a single cutoff map $c$. At every period where the
   cell has a tail bound, the cutoff limit exists on the entire
   cell for these labels.
2. Index by arity, spanning labels and cell. Use the subtraction
   identity on the cutoff limits and a tail estimate for those
   limits. Select one period map $p$. Extend the iterated property
   to all labels.

In [CommonStatement](CommonStatement.lean), `Bounds R` supplies
the first bound for all sufficiently large periods on a cell.
The same constants bound the resulting limits there. The canonical
`limUnder` defines a total array, with convergence only where proved.
No small period has to work for every arity.

In [CommonSplit](CommonSplit.lean), `FixedBounds R` supplies
the first estimate at **each** period. This allows extension to
all labels already after the first selection. The second estimate
is imposed only on the resulting limit arrays. It can therefore use
a separate argument that requires convergence in the cutoff.
No uniform estimate on the prelimit in both indices follows or
is required for this version.

### If a period is too small for these fields

The [draft team](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1741#issuecomment-8202836772)
asked for both the separate estimates and an eventual first bound.
[CommonTail](CommonTail.lean) keeps the following property during the
span induction. For the chosen cell and the chosen label tuple, there
is a tail of periods on which the cutoff limit exists for **every**
tuple of profiles fitting that cell. This property is stable under
addition. Intersect two period tails and add the two convergent
sequences at every profile on the intersection. The argument for
complex scaling uses the original tail. A label expansion is finite,
so no uniform period is required across the spanning set.

[CommonLate](CommonLate.lean) applies the second estimate to each
actual limiting number. On the intersection of the tail where the
cutoff readings exist and the tail of the second estimate, this pays
for the canonical array used by the period selection. Its values
at the other periods play no role. The result is the original
`Selection R` with both increasing maps. In particular this proof
places no bound on a chosen value of `limUnder` at a divergent
sequence and uses no finite-cutoff estimate uniform over periods.

[Back to the statement](README.md)
