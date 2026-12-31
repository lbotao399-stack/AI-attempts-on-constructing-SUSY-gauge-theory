# Products in the adjoint overlap lattice law

## From product convergence to an estimate

Use one sequence of regulators R and a fixed field word l of length k.
On a box D let u range over tuples of single-position Schwartz tests
whose closed supports lie in the compact sets Dᵢ. Require the entire
rectangle to lie in the strict time ordering. The hypothesis is
convergence for each tensor to its specified integral against G, with
the target time factors. A different subsequence for each tuple would
not meet this hypothesis.

1. The lattice sum at stage n gives a continuous scalar function of
   the tuple by [finite evaluation](TargetProductReadings/LatticeContinuous.lean).
   Product convergence makes the readings bounded in n separately at
   each tuple. The closed sets with bound N cover the complete space of
   supported tuples. [Baire](TargetProductReadings/ProductBaire.lean)
   puts a nonempty open rectangle inside one such set.
2. Pass to small perturbations of the origin. Expand the tensor of
   differences as a signed sum over all subsets of slots. Each corner
   belongs to that bounded rectangle. The resulting [bound](TargetProductReadings/RectangleBound.lean)
   costs at most $2^k N$. Each slot now has a finite set of seminorms
   and a positive radius.
3. For the joint Fourier parameter ξ, project the inverse chart into
   the contributions of each position. The exponential of their sum is
   the product of the individual exponentials. [Factorization](TargetProductReadings/ModulatedProduct.lean)
   keeps each support inside its Dᵢ. The derivative of a linear phase is
   constant in position and grows at most linearly in ξ. Induction and
   the [Leibniz bound](TargetProductReadings/ShiftOrder.lean) give a
   polynomial bound in $1+‖ξ‖$ for every required seminorm.
4. Divide all k factors by the same positive number, one plus the sum
   of their seminorm-to-radius ratios. This enters the open rectangle
   even when some seminorms vanish. Undo the division by multiplying
   by its kth power. This proves [a polynomial bound](TargetProductReadings/ProductPolynomial.lean)
   uniform over n and ξ for the selected tensor window. The degree
   and constant may depend on the window and word.

## Joint support and the two limit statements

Choose product plateaux covering a compact ordered K and take a finite
subcover. Combine the plateaux by $f+g-fg$. Products of two tensors
are tensors and the supports intersect, so the resulting function b
lies in the [finite span](TargetProductReadings/FiniteSpan.lean) and
equals one throughout K. The zero case covers an empty K. The continuum
integrals in [subtraction](TargetProductReadings/Subtract.lean) are
integrable by compact support away from collisions and the Euclidean
hypotheses. Bounds add after increasing the polynomial degree.

The resulting oscillatory readings meet the hypotheses of the
[window theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a10a879db032342c1827ff23ea89acd31cf7e5a0/n1/research/target_uniform_order_20261231/TargetUniformOrder/Window.lean).
Use identical rows indexed by m. Uniqueness of the inner limit makes
its value eventually constant in m. Hence the original sequence
itself converges on every joint test. Restriction to products proves
the converse. This argument needs no mesh or period condition.

For the existence statement, start instead with any witness of the
original two-index `LatticeLimit`. Apply the preceding package's finite
criterion, choose one successful regulator at each stage and restrict
to products. In the other direction, an admissible sequence makes the
identical rows satisfy every path condition. These arguments permit a
change of witness in [product_iff](TargetProductReadings/ProductRoot.lean).

## The finite lattice identity

Write the insertion in slot i as the sum over sites x of
$a^4 u_i(\mathrm{position}(a,x))$ times the linear combination of raw
lattice fields with row $Z_{l_i,*}$. Expand the list product by
[ordered finite distributivity](TargetProductReadings/OrderedExpansion.lean).
The head site and tail tuple enumerate all assignments by `Fin.consEquiv`.
No two Grassmann entries are exchanged. The scalar factors give the
power $a^{4k}$ and the tensor value. The empty word uses the empty product.

The mixed [fields](TargetProductReadings/TameFields.lean) and their
ordered products meet the tameness condition, including the scalar
subtraction in each bilinear. [Step 3](TargetProductReadings/FineLaw.lean)
gives integrability of the weighted Berezin numerators and a nonzero
vacuum integral. This justifies the finite sums inside the integral.
The common denominator then gives the exact `Paper.latticeCorrelation`.
This uses the fine gauge law of the [target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/Target.lean#L42-L80)
and needs no cutoff-independent positive lower bound.

## Periodic and antiperiodic images

The lattice coordinate uses `ZMod.valMinAbs`, including the tied
half-period. Its absolute value is at most $Na/2$. At a fixed positive
period, compact support bounds all possible nonzero images by a
[finite set](TargetProductReadings/Images.lean) uniform over lattice
sites. Full-period shifts reindex the sum with sign
$(-1)^{|l_i|\sum_\mu n_\mu}$. The parity condition on Z lets this
sign [pass through the matrix](TargetProductReadings/PassBlock.lean).
Independent shifts therefore preserve the absolute value. As the
period grows, all nonzero images have norm at least half the period.
Fixed compact supports eventually lie strictly inside this radius.
This last assertion concerns a fixed tuple. It supplies no estimate
uniform over translated boxes.

## Which integral errors remain

The raw change of variables that flips every generator preserves
the Gaussian and the top coefficient. The determinant sign is one
by even cardinality. The parity-preserving matrix makes the ordered
product an eigenvector with eigenvalue `wordSign l`. A negative sign
forces zero already at the [Berezin coefficient](TargetProductReadings/OddFine.lean).
In the continuum the spin element $(-1,-1)$ fixes positions and has
the prescribed parity action on labels. [Rotation covariance](TargetProductReadings/EuclideanSign.lean)
at distinct positions gives the same vanishing. Scalar subtraction
in the bilinear preserves this parity. The empty lattice and continuum
words both give one.

For each remaining product write A for its covered marked integral,
D for the vacuum integral and z for the proposed pairing. With $D\ne0$,
$|A/D-z|<ε$ is exactly $|A-zD|<ε|D|$. [RelativeReads](TargetProductReadings/RelativeError.lean)
requires this for every positive ε eventually, with a threshold
depending on the test. Even parity counts the fermionic slots only.

There is an extra reduction when the inputs satisfy eventual one-point
centering. [Step 11](TargetProductReadings/OnePoint.lean) gives this
on sufficiently divisible sizes $M\cdot2B$ for a sufficiently tight
cutoff depending on B. The [cutoff construction](TargetProductReadings/Cutoff.lean)
uses the trace identity of Step 24 and a smooth positive bump near the
identity. One example has $M=(n+1)^2$ and $a=1/(n+1)$. The coupling
may be any sequence diverging to infinity and the matrices must
preserve parity. These conditions give a kinematic example only.

Continuum translation invariance makes a one-point value constant.
Pairing with a unit-mass compact test detects its value at the origin.
Thus the two centered continuum values are necessary and, together
with relative estimates for even-parity words of length at least two,
sufficient on such a sequence. Neither the existence of those estimates
nor the remaining Euclidean and symmetry data follow from the grid.
The fixed-period and large-volume arguments of the paper need their
own physical input.

## Diagnostics

With the frozen inputs and Lean 4.32.0 the unmodified
[Paper.TargetTests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/TargetTests.lean)
emitted 108 internal simplifier diagnostics about `Lean.Expr.appArg!` or
`Lean.Expr.appFn!` expecting an application. They occurred in
`sigma_adjoint` and `test_energy` (72 and 36 respectively).
The stock compiler returned zero. Turning on `LEAN_ABORT_ON_PANIC=1`
for those upstream proofs stopped elaboration. The verifier permits the
stock behavior only in that one upstream module and checks the messages.
It runs `leanchecker -v Paper.TargetTests` on the resulting module with
aborts enabled. That replay passed.

For a separate diagnostic run, use the build command in the
[README](README.md) with `--out proof163 --explicit-entries --fresh`.
The verifier first checks the frozen source. In the temporary tree alone
it changes two `simp` invocations to use the four explicit matrix entry
lemmas instead of `cons_val` and checks the resulting source hash.
The two theorem statements stay fixed. All modules built in this mode
with aborts enabled and no panic messages. The 61 local `.olean` files
and `Check.olean` were byte-identical between the two builds. The test
module itself differs. The stock and explicit-entry builds both passed full kernel replay
from the external client.
