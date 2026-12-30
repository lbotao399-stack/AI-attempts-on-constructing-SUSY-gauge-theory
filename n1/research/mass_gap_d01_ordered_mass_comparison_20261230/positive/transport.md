# Transport with the same witnesses

The inputs are the estimates in [`Uniform`](Uniform.lean) for
centred functions. They come from the [choice of masses](proof.md).
Here are the data retained by the transfer.

## Ordered and plain readings

For the two [ordered field choices](Programme.lean), use the
old ordered subtraction or its one-point correction. Keep the
plain map and take the scalar prescribed by `tiedScalar`.
Both choices give the ordered mass comparison and the plain
mass comparison. With these data, the graph's `Contact` is
equivalent to the **zero-mass** `ContactIsLower`. The forward
direction is a projection. In the reverse direction compare
at the following three steps, spending $\eta/3$ at each.

1. Plain at the selected mass to plain at the origin.
2. Plain at the origin to ordered at the origin.
3. Ordered at the origin to ordered at the selected mass.

The order is the maximum of three orders depending only on
the finite label set. In particular the comparison in
[`inherit_contact`](Contact.lean) has the required order
before any word length is chosen. This step does not
construct the zero-mass contact transformation.

## Limits and bounds

Fix a word and period. All seminorms used on this finite
list have a common finite bound, so the centred comparison
gives [`SameCorr`](FiniteWords.lean). It is symmetric and
passes to any two strictly increasing subsequences. In the
definition of the iterated limit one keeps the **same**
inner limit for each period. The entire outer limit, all
entries of the sector data, the reconstruction and the
hypotheses on the limiting theories are then unchanged.
See [`SameCorr.lattice` and `selections`](Limits.lean).
In particular this is a bijection of selections with the
same indices and limiting Schwinger functions.

To compare bounds one must include the test factors.
[`Uniform.seminorm`](Homogeneous.lean) gives, for fixed labels
and all sufficiently large $N$, for $i\le N$ and arbitrary tests,

$$
 \left|R.\mathrm{corr}_{iN}(V,f)-S.\mathrm{corr}_{iN}(V,f)\right|
 \le (N+1)^{-1}\operatorname{semi}(\mathrm{norms}(r),f).
$$

The proof rescales every slot, treating zero factors too.
A bound with coefficient $C$ can be enlarged to
$\max(C,0)+1$ with the union of the seminorm sets.
This gives both directions for `Bounds`, `FixedPeriodBound`
and `LimitBound` in [`bounds_iff`](Bounds.lean).

Given the old mixture $L(s)$ define the new one by composing
$L$ with the selection equivalence. [`reconstruction`](Reconstruction.lean)
then transfers the tie, null fields, vacuum energy, nonvanishing
of $\Xi$ and the sector clause in both directions. Vacuum
nonvanishing at the lattice uses the finite theorem.
No existence of any selection is assumed in the comparison.

## Magnetic data, currents and the five hypotheses

[`magnetic`](Magnetic.lean) retains the small torus, scales,
normalizer and profiles. Its reference coefficients are those
of the common map. Under the origin renormalization hypothesis
the plus identification follows from the
[bilinear equality](Bilinear.lean) with the
[naming clause](Plus.lean). The expression for the twisted
pair is **equal** to the old one. Its lower estimate remains
an input if needed. `Xi.MassZero` comes from the centred
comparison, applied also to its labelled linear combinations.

[`flux`](Flux.lean) uses finite sums of the fixed-period
errors and equality after erasing the mass. It preserves
`Energy.BoxFlux` in both directions. [Word limits](WordLimits.lean)
and [Ward identities](Ward.lean) use the same selection
map. Make the ordered functions at zero with `swap D X.R X.z`.
The inputs in [`Five`](Bundle.lean) are

* filled cells, reflection positivity and many fields there,
* separated words at zero mass for the chosen Euclidean
  functions, under the graph's energy choice and flux hypotheses,
* the ordered Euclidean Ward identity at zero mass.

No positive-mass word estimate occurs in this list.
For the [joint result](Together.lean) use also the plain
reference renormalization, $0<D.a_0$ and the reference
contact condition. The remaining leaves for the full
construction of the lattice theorem are outside this result.

## General trajectories and the coupling interval

For an arbitrary admitted trajectory the same calculation
is made for the [increment](Increment.lean) above its own
[baseline](Baseline.lean). At a positive baseline the
denominator is nonzero by positivity of the finite integral.
At zero use the massless result. The comparison now uses
the exact original means and the new means for that one
plain renormalization. The [radius argument](Radius.lean)
imposes the decay bounds on the increment itself. Adding
the old decay law preserves admissibility and the
[limit witness](Strict.lean).

In `FinalAE` the successful selections are existential
**inside** the condition on a coupling. For a successful
trajectory choose one such witness with period and cutoff
indices $p,c$. At full index $N$ add the increment constraints
of each chosen row $j$ with $c(j)=N$. It is enough to inspect
$j\le N$ since $c$ is strictly increasing. This gives a
positive increment on the whole trajectory whose restriction
serves that witness. For an unsuccessful one just impose
the cap and decay constraints. See [`before_selection`](Subsequence.lean).

[`family_positive`](Couplings.lean) chooses these increments
separately for each coupling. It keeps the interval, the
mass-erased trajectories and the successful set by inclusion.
This suffices for the almost-everywhere conclusion. The
proof supplies neither regular dependence of the chosen
increments on the coupling nor one increment valid for all
couplings. It does not perturb any of the other parameters.
