# Exact Haar base marginal of the original finite chronological history

The original native PositiveHistory/SeaHistory.lean and
MovingObserver/MovingActual.lean take a history measure nu and
a microscopic link map links with
Measure.map links nu = linkMeasure n. This note supplies that
antecedent for the original **finite raw chronological draw law**
at an arbitrary fixed finite deterministic parameter schedule.
It uses the actual normalized §7.1 site, bond and noise
kernels, as well as the original separate repair variables.
It does not claim that a fixed or increasing sequence of these
parameters realizes the admissible global fitted unmarked
stationary bank or its integrated marked estimates.

## 1. Original site and bond labels, including ignored tags

The original §7.1 (November donor commit
6ca21d98b4022263fd7f2a3de5b5913b8495ee02, pp. 36–38) states
the precise selection rules used here. On a finite physical
torus there are finitely many true sites, positive bonds,
and every finite stencil has finitely many potential axial
orders/path sample labels. A physical site/bond owns its
original tag: different translated lifts or consumers of
that tag read the **same** label. Different potential labels
with identical numerical outputs remain distinct.

At a fine field U, the original complete root-loop tests use
strict inequalities for continuous fundamental path chord
functions of U. Their joint passing event is Borel. On this
branch the actual rooted frame minimizer is the unique
analytic one of §8.7, with h_(Ly)=1; it is consequently Borel
on that branch. The original reference tag is sampled with
its reference probability even though its value is ignored
by the minimizing frame map (likelihood one). On the
complement use the original eligible axial alternatives:
each eligibility predicate is the displayed chord inequality
of §7.1, hence Borel, and §10.1 ensures the nonempty finite
eligible set. Choose its prescribed uniform distribution.
The output frame for each such label is an actual finite
path product, hence Borel on its eligible event. The
piecewise actual frame reading, with its full finite label
selected, is therefore Borel. No fallback replaces the
original root minimizer on its passing branch.

For a physical positive coarse bond b, use the already
selected **two** physical endpoint site frames to construct
all its original samples X_x. They are Borel functions of
the fine field and those selected outcomes. The original
finite smoothing weights w(x-Ly) are nonnegative with total
one, retaining every original support label. The objective
Q -> sum_x w s(X_x Q^-1) is continuous in Q on compact SU(2)
and Borel in its parameter tuple. Its infimum is a Borel
function: take the infimum over any fixed countable dense
subset of the compact group, which equals the continuous
minimum. Thus the original minimum-below-delta_Q test is
Borel. On its true branch the actual unique analytic minimum
of §8.7 is again Borel as a function of its samples. On the
complement the original X_x is sampled with probability w.
On the minimizing branch the reference tag is drawn with
its prescribed reference distribution and ignored. The
reverse bond uses the exact inverse of the **one** selected
positive-bond outcome; it is never drawn separately.

One may express these laws with the original independent
finite reference tags and their likelihoods as in §7.1.
Equivalently, for each actual site/bond given its earlier
data, if a reference tag a has probability r(a) and likelihood
ell(a), draw its full label with conditional probability
p(a)=r(a)ell(a). The original normalized eligibility/sample
rules give sum p=1; minimizing branches give ell=1.
This equality is on labels, not only on distinct numerical
output frames/predictors. Ignored labels are retained, so it
also defines the original raw extended history law including
these reference labels, not a quotient of that law.

Here is an explicit finite probability construction of this
last conditional draw. Enumerate the original finite
reference label set once as a_1,...,a_M and use the Borel
probabilities p_i(data) >= 0, sum p_i=1. With one independent
uniform real u on [0,1], choose a_i exactly on

```
sum_(j<i) p_j(data) <= u < sum_(j<=i) p_j(data).
```

At u=1 (a null event) choose the last original label having
strictly positive conditional probability, which exists because
the probabilities sum to one and is a Borel finite test. This
keeps the map total even on a type restricted to legal records.
Zero-probability labels have empty intervals. The intervals are
Borel in (data,u), and their conditional Lebesgue masses are
exactly p_i.
Thus the entire finite conditional selection on the original
label space is realized by a measurable map, without
retuning probabilities or resampling shared labels. This
uniform-coordinate implementation is used only to construct
the original law by pushforward: the dummy uniform coordinate
is not part of the physical source.

## 2. Exact original positive link noise and repair law

On the deterministic stage with coupling beta>0 and actual
prescribed kappa_noise>0, draw one centered noise V_b for
every physical positive coarse bond, independently of the
earlier data and the current labels, with the original
probability Haar density

```
d eta_beta(V) = Z_beta^-1 exp(-beta kappa_noise s(V)) dHaar(V),
Z_beta = integral exp(-beta kappa_noise s(V)) dHaar(V).
```

Here s=r^2/2 is the exact original normalized fundamental
chord cost (equal to the operator-chord cost for fundamental
SU(2)). The normalizer is strictly positive finite since
0<=r<=2; no fitted or gauge denominator is needed. For the
one actual selected predictor Q_b, set the raw coarse
link U_b=V_b Q_b. This product map is continuous in its group
arguments. Conditional on every earlier field and shared
tag, right Haar invariance yields exactly

```
d probability(U_b | those data) =
  Z_beta^-1 exp(-beta kappa_noise s(U_b Q_b^-1)) dHaar(U_b).
```

For all positive coarse bonds the conditionally independent
centered V_b give exactly the original normalized conditional
product kernel, not an approximate Gaussian or a modified
coarse measure. All reversed and translated occurrences read
that one U_b. If the actual numerical wave and fitted gauge
parameters are supplied, those deterministic parameters are
kept in this same chronological draw; no stochastic selection
of beta is used in the original proof.

The original tree choices belong to their physical cells.
Use their actual given finite probability distributions,
drawn once per cell, with all their labels. The original
Repair §1 construction additionally draws its instruction
field xi with its **entire prescribed joint finite law**
(in particular it is not asserted to consist of independent
site colors), and independent Haar site frames at the true
sites. Draw these independent data at the original lattice
and preserve their actual sharing in every overlapping
window. The original repair and raw-tree clipping
Integrand §1 are piecewise Borel finite window maps by
their original source theorem. They may be appended as
deterministic functions of this same history; they do not
replace the raw links in the physical sea. There is no
condition on the absence of an exceptional flag.

## 3. Actual finite history as a pushforward, and no new sea

Let the microscopic original configuration be U_N on its
literal periodic SU(2) link torus, with normalized product
Haar measure lambda_N = linkMeasure n. The physical
fermion all-four-AP seams are fixed signs, not additional
random variables. Let E be the finite product of the
independent uniform choice coordinates, independent
centered eta_beta noise coordinates for each positive
physical bond/stage, the original prescribed full
instruction-field probabilities and site frame/other
independent auxiliary probability coordinates. Every one
of these factors is a probability; the original joint
instruction law is one whole factor where appropriate.
A finite product is a probability measure eta.

On the product space Config n x E with product law
lambda_N x eta, start with the original microscopic
configuration U_N. Construct all actual site frame tags
on that fine field by §1, all bond tags on those already
chosen shared frames by §1, the actual coarse positive
links by §2, and the original trees/repair data in their
prescribed order. Iterate the same measurable finite
recursion from finer to coarser. Retain every original
raw stage field, physical tag, tree, noise and repair
label/read used in the original history. The resulting
finite chronological record map

```
H : Config n x E -> actual raw extended history space Omega
```

is measurable by induction: each stage uses Borel finite
maps of previous records and its own independent coordinates.
Its history record includes U_N itself. Define nu to be
the pushforward of this product probability by H. On actual
history space define links as projection to that literal
original microscopic component. In particular

```
links(H(U_N,e))=U_N             pointwise for every (U_N,e).
```

For a nonnegative Borel test of the whole history, the
pushforward integral equals its product-space integral.
Integrate the auxiliary variables in the original
chronological conditional order (Tonelli for nonnegative
tests). At each selection coordinate §1 gives precisely
the original sum over finite reference tags with their
actual normalized likelihoods. At each noise coordinate
§2 gives precisely the original translated Haar
conditional kernel. All actual instructions/tree/frame
laws are the original ones. Induction on the number of
stages gives equality with the **original** iterated raw
draw law on every such test, including tests meeting
several overlapping windows and reading inactive labels.
For integrable signed or complex tests use decomposition
into positive/negative real and imaginary parts. Thus
this pushforward is not merely some probability with the
correct base marginal: it realizes the literal original
normalized conditional law, with all shared labels.

Now for any measurable microscopic link set A,

```
nu(links^-1(A)) = (lambda_N x eta)(A x E)
                = lambda_N(A) eta(E) = lambda_N(A).
```

This supplies exactly
Measure.map links nu = linkMeasure n of the native
PositiveHistory and MovingObserver receiver. Equivalently,
map composition and the pointwise identity send the
product probability first projection to its base factor.
The history law itself is a probability. There is no
random postselection event in the equality; conditioning
on a successful future fit, weight clipping at failed flags,
or treating an exceptional event as a renormalized
history law would generally destroy it.

For m>0 on the same original finite admitted all-AP
physical regulator, keep the original density

```
w_m(U_N) = gaugeDensity(beta_bare,U_N) Re Pf(C D_m(U_N)),
Z_m = integral w_m d lambda_N.
```

The original finite positive-mass positivity and Z_m>0
are the precise physical premises/proved original finite
orientation theorem, not consequences of an auxiliary
choice law. Define the positive history measure
nu.withDensity(ofReal(w_m(links)/Z_m)), exactly the
native SeaHistory `sea` and ActualTiltSea `physicalHistorySea`.
The marginal calculation shows its mass equals one, and
the expectation of any actual history test under this
measure is its original microscopic physical sea
integral followed by the same original conditional
auxiliary draw kernels. It follows directly that the
bare microscopic gauge measure is unchanged. If a test
carries the exact ordered physical fieldWord divided by
the original vacuum, use the original undivided coefficient
identity on its support (and zero gaugeDensity off support)
as in ActualTiltSource. There is no second sea, fitted
field pointwise inverse at m=0, or new normalization
for an overlapping auxiliary observer.

## 4. Source binding and scope

* November §7.1 pp. 36–38, §8.7 and §10.1 at
  6ca21d98b4022263fd7f2a3de5b5913b8495ee02:
  rooted frame/positive bond finite label laws, measurable
  minimizing and eligible branches, normalized Haar noise.
* Original Repair §1, blob
  675aca93ccc4f06c717cfcd21657901feff34368.
* Original Integrand §1, blob
  dc0a6858fefc82611ae90ddf0666941a96b87f26.
* Original PositiveHistory/SeaHistory.lean,
  blob 05dac2f1fcf5d6fed6b358bbbbcdce728c9dd29c,
  history_integral and sea_probability; original
  MovingObserver/MovingActual.lean blob
  34e00d3cd557e10f001b311df3b9c0927a1a66d4, actual_selection.

This is a finite measurable raw history-law construction with
the original marginal, conditional on the original actual
local predictor/repair source theorems and prescribed
deterministic parameters. It supplies the (h\mu) antecedent
of the original positive history finite consumer.
It does not construct a parameter sequence satisfying the
global stationary E/K fit, prove the integrated marked
Local/running estimate, or produce the U07 continuum target.
The needed original measured and path-map finite receivers
and full source compiler remain separate obligations.
This proof is source-level mathematical, not a strict
Lean replay of the entire chronological law and not an
additional U1 score.

Independent exact finite diagnostic: run
`python check_chronological_history_sea.py`. This toy
three-element-group example compares 1,323 complete
two-stage raw records, including ignored minimum reference
tags, eligible conditional labels, duplicate numerical
samples and shared predictor occurrences. The direct
likelihood-weighted reference law equals the conditional
interval-pushforward law record by record. It checks the
exact original-style Haar base marginal, one normalized
positive base reweighting and an arbitrary mixed history
source (value 3104249/930240), using rational arithmetic.
It is an illustration of the measure identity, not the
actual SU(2) history or a fitted bank experiment.
