# Two continuum applications on one sector

Fix a disintegrated theory $T$ on the common set of probability one
in [the sector construction](physical-sector.md). At this point we have
`h : GoT.SYM T`, the original field reading $V=b\phi$, its mean
$u=bz$, the square $u^2=t\ge\delta>0$, and the field and energy
controls of the construction. The family hypotheses are still open.

There are two continuum arguments to distinguish.

* [E4.lean](SectorGap/E4.lean) applies the physical-circle endpoint
  of the native E4 proof. This yields a threshold from `SYM T` alone.
  This first call is used for the obstruction to Gaussianity.
  [PhysicalSource](SectorGap/PhysicalSource.lean) then uses the
  [original tagged E4 application](tagged.md) on the
  [actual registry](registry.md). Its threshold is retained by
  `CheckedSector`. The [compensated source](matching.md)
  supplies another call using [finite unmarked moments](plaquette-moments.md).
* [Registered.lean](SectorGap/Registered.lean) also calls
  `XuGap.MultipletChart.gap_from_continuum`, the endpoint named
  by the official H1 contract, when the additional data of §5
  are available. It supplies a second threshold on **the same**
  joint spectral measure. The closed projections agree. The real
  numbers defining the cuts need not be equal.

Neither call uses `GoT.gapOfTheory` as a black box. There is no change
to the official proof registry or any proposal to replace its target.

## 1. Compact real tests

The 4.19.0-compatible
[GoT model](../gap_of_theory_20261227/WardDag/Model.lean)
has a test slot for *every* real Schwartz function. Its real and
imaginary parts work as intended on that space. The extra chart
property `allTests` asks to reach every real slot as one part of
a **compactly supported** complex test. Taking the model unchanged
would impose a false condition on its test space.

Here is the obstruction in [TestSupport.lean](SectorGap/TestSupport.lean).
If every Schwartz function had compact support, the complete Schwartz
space would be the union, over integers $n\ge0$, of the kernels of
evaluation at $n e_0$. Each kernel is a closed subspace. Baire gives a
kernel with interior, hence equal to the entire space. A smooth cutoff
equal to one near that point contradicts the conclusion. Both parts of
a compact complex test are compact. Surjectivity onto all real slots
would therefore make every Schwartz function compact.

[CompactChart.lean](SectorGap/CompactChart.lean) restricts the slot type
to compact real tests. The map from complex tests is total, and on
compact inputs its two components are the original ones. In particular
each compact real test is reached. The proof must also recover the
original detection of labels. Suppose two labels give equal smearings
on the restricted slots. For the difference, first test on real and
imaginary parts of a compact complex test. For each smooth pair of
vectors the continuous point matrix element integrates to zero against
all such tests. `WardLib.ModelPinned.read_unique` makes it zero
everywhere. The point-field theorem now makes the original smearing
zero on the Schwartz space, including the appended identity component.
The original detection rule applies. This also proves equality for
the parity slots separately.

The restriction leaves the Hilbert space, resolution, vacuum, point
forms and operators on compact tests unchanged. The involution on
the tagged names is $(p,w)\mapsto(p,\operatorname{st}_h w)$. Its
adjoint property is checked using these same smearings.

## 2. Current and scalar

[UnitCurrent.lean](SectorGap/UnitCurrent.lean) specializes the
multiplet, model and charge constructions of GoT while retaining
the equality `M.c = 1` from the choice of the current. This is the
coefficient in the expression of the current through the physical
spinor components. The two charge conventions also interchange the
dotted and undotted fields, with the epsilon contractions and
$\sqrt{2/T.a}$ factors in `Ward.Model`. The charge law in this
normalization gives `weakNormalization M.C 2`. Testing it on words
and passing to the compact chart gives the measured stress law with
$\kappa=2$. An unspecified nonzero coefficient would not suffice
for this step.

The scalar in the converted multiplet is $\bar\phi$, with identity
coordinate zero. Write $\phi^\star=c\bar\phi$. Involutivity and the
nonzero descendant of $\phi$ imply $c\ne0$. The vacuum functional
and one test of nonzero integral give

$$
 c\,m=\overline z,\qquad m=\operatorname{mean}_{M.C}(M.s).
$$

This is `scalar_pin`. Since $bz$ is real, `real_pin` gives the exact
conversion
$$
 (\overline b\,c)m=bz=u .
$$
In particular the square of this **calibrated** reading is the real
$t$ measured on the two lattices. No separate choice of the phase of
an eigenvector is involved. Independently, `point_signal` computes
the vacuum reading of the literal even slot of $V$ at every position.
The calculation does not identify $m$ with $u$ absent the displayed
factor. This distinction matters in comparisons with a registry
which fixes a particular point label for its scalar.

## 3. E4 from the selected fields

[Continuum.lean](SectorGap/Continuum.lean) follows the upstream
construction through the spectrum, static fields, rotations,
Ward model, tensor hook, product and radial expansion. The polynomial
field bounds, charge algebra, current, short-distance coefficients and
chiral relation all come from the **same** `h`. At the last step it
takes the radial estimate and the sheet estimate into
`GlueLemma.circles_of_spacelike`. Its output is a physical circle
estimate on this model. [CompactCircle.lean](SectorGap/CompactCircle.lean)
transfers it to the restricted chart.

For a stress index $p$, the native label used in E4 is

$$
 (\mathrm{false},\ \mathrm{stressReading}(F,2,\mathrm i,p)).
$$

The odd component vanishes. The even smearing is the original
field smearing, and the tested adjoint fixes that label by the
tensor reality identity. Coverage of the sector labels and parity
supply the Ward law. This constructs `NativeE4SourcePacket`.
The preceding normalization and the compact-test results give its
`ActualNormalizedChart`. The cap is taken from the spin frame.
Nonvanishing of $m$ is already part of the product proof and
also follows from §2.

These are the hypotheses of
[`NativeE4SourcePacket.terminal_of_circles`](../mass_gap_h1_odd_curl_from_circles_20261229/OddCurlFromCircles.lean)
from #1503. That theorem derives the required odd decays from the
circles. The present application assumes no extra all-shell bounds.
It retains `OriginalD6PointDecay`, $e>0$, $HP(e)=0$, the vacuum
line as the range of the cut, and the joint-support inequality.
The zero-energy law and the two vanishing vacuum charges come from
the constructed fields. The pointwise projection formula follows
from the vacuum normalization and uniqueness.

`same_threshold` transports this very $e$ back through the joint
calculus. It gives both the smooth-vector estimate and the closed
projection on the whole Hilbert space. The proof uses the
cut/low-space comparison and the gapped null-set lemma from
`WardProof.Goal`. See [the projection argument](physical-sector.md#5-closed-projection-and-joint-support).
The real vacuum scalar in §2 is therefore the coefficient of this
projection on the vector made by the physical field. An odd
excitation in its complement is exhibited in
[Particles.lean](SectorGap/Particles.lean).

The model used here satisfies `A.M.Z = G.sector` for an actual
registry. The equality follows from [registration](registry.md)
and the identification of the tagged quotient with the physical
labels follows from [the compact smearing argument](tagged.md).
These are proved comparisons on a theory constructed conditionally
from the lattice hypotheses. The construction does not produce an
unconditional trajectory.

## 4. Strong locality as a moment problem

The other endpoint uses an ambient net. Its bounded locality is a
serious issue for unbounded smeared fields. Commutation on smooth
vectors does not, on its own, establish commutation of the graph
projections.

For a closed field graph use its four bounded entries
`blockIn`, `blockOut`, `approx 1` and `effect 1`, in row order.
Diagonal entries are even and off-diagonal entries have the
parity of the field. [GraphPair.lean](SectorGap/GraphPair.lean)
and [Ambient.lean](SectorGap/Ambient.lean) prove that existence of
the required ambient net is equivalent to graded commutation of
the sixteen pairs of entries for every pair of compact smearings
at spacelike separation. The forward implication uses membership
in the local algebras. For the reverse implication generate each
local algebra by the bounded entries, carrying the grading through
the commutant construction.

Here is a sufficient test on words. For a smeared field $A$ write
$A^\sharp$ for its formal adjoint on the common smooth domain. Put

$$
 D_0(A)=1+A^\sharp A,\qquad D_1(A)=1+AA^\sharp .
$$

On that domain, entry $E_{ij}(A)$ of the graph satisfies

$$
 E_{ij}(A)D_j(A)=N_{ij}(A),\qquad
 N(A)=\begin{pmatrix}1&A^\sharp\\ A&AA^\sharp\end{pmatrix}.
$$

To see this, project $(x,Ax)$ and the orthogonal vector
$(-A^\sharp y,y)$. These identities only apply on the stipulated
domain. On vectors of the form $D_j(A)D_l(B)v$, move the even
denominators past the separated field and use the graded product
law for the numerators. The two bounded products agree with the
proper sign on this range. Density of the range extends the
identity to all vectors. Taking adjoint labels and conjugate test
functions reduces all four denominator choices to $D_0D_0$.
This is [GraphRange.lean](SectorGap/GraphRange.lean).

For $X=D_0(A)D_0(B)$ ask that for every compact polynomial vector
$x$ and every $\epsilon>0$ there is a compact polynomial vector $y$
such that

$$
 \operatorname{Re}\langle x,x\rangle
 +\operatorname{Re}\langle Xy,Xy\rangle
 <2\operatorname{Re}\langle x,Xy\rangle+\epsilon .
$$

This uses three scalar moments. The inequality is exactly
$\|x-Xy\|^2<\epsilon$. Density of the compact polynomial vectors gives
the desired range condition. Conversely, if the range on smooth
vectors is dense, approximate a smooth preimage in a sufficiently
high energy norm by compact polynomial vectors. Each factor
is controlled by the field bounds in that norm. The approximation
therefore carries over to its image. [WordRange.lean](SectorGap/WordRange.lean)
and [Locality.lean](SectorGap/Locality.lean) prove the equivalence
of `Moments` and `JointRange`. They do not infer this extra density
from weak commutation. There is also no claim that these three
scalar readings have bounded word length uniformly in $x$ and
$\epsilon$.

One can alternatively ask for a factorial bound on each alternating
word in a **single** smeared field, with a constant allowed to depend
on the word vector and on the field. [The one-field argument](one-field.md)
proves density for the product of the two denominators from those
individual bounds. The proof first uses finite spans of positive powers
of a symmetric operator, then uses commutation on the invariant domain.
It never assumes a joint spectral measure for the two unbounded fields.

Once the net exists, [Pure.lean](SectorGap/Pure.lean) uses the
scalar weak commutant theorem for the compact polynomial fields
to give the full algebra on the whole region. This is distinct
from the extremality of the polynomial state in §3 and
[physical-sector.md](physical-sector.md), which does not need
the ambient net.

## 5. Remaining data for the registered call

Here the finite-dimensional part is a comparison of actual
readings. Let $O(t)$ be the value at the prescribed pair and axis
of the Wilson table formed by the supplied polynomial rows and
window. Let $W(t)$ be the GoT word of the same two scalar fields,
whose eventual value is the averaged label with both the
operator and identity coefficients at scale $e^{-t}$. Let $D(t)$
be the finite correction and $q$ the right-hook charge at
`spinUnit 1`. Take the span $S$ of the coefficients in $O,W,qD$.

For any separating family of spectator functionals, successive
restriction to kernels picks a finite subfamily $K$ separating
$S$. At each step the remaining kernel dimension drops, so
$|K|\le n_O+n_W+n_D$. Use that family to check

$$
 \ell_i\big(O(t)-W(t)-qD(t)\big)\longrightarrow0
 \quad(i\in K).
$$

The individual coefficients need not have ordinary finite limits.
For any common finite-part functional $L$ the vector
$O_L-W_L-qD_L$ belongs to $S$. Each chosen functional kills it by
the displayed limit, so separation makes the vector zero. The
GoT short-distance identity has primitive $Y$. The corrected
identity then has primitive $D_L+Y$ with the **same** scalar
and unit. This proves the `WilsonIdentity` used in the second call.
See [FiniteReadings.lean](SectorGap/FiniteReadings.lean) and
[Match.lean](SectorGap/Match.lean).

`Readings h A` still asks for the spectator and site data, separated
tests, exterior turns, tensor window and rows, test spaces,
containment, row covariance, a correction with the above finite
comparison, collision errors and surface remainders. They are
additional analytic inputs. `Inputs h A` adds the bounded graph
commutation of §4. `Ready T` asks for such a model whenever the
sector has the SYM proof. `Measured T` suffices by providing readings
on a single model together with either `WordRange.Moments T` or
`WordRange.Alternating T`.

If the registered data exist, `choose_ready` takes a model carrying
them for the E4 call as well. Otherwise the constructor of §3 is
available. In the first case the tagged application gives $e$ and
the separate continuum theorem gives $r$. For every vector $v$
the two closed cuts satisfy

$$
 J.\mathrm{cut}(e)v=\langle\Omega,v\rangle\Omega
                    =J.\mathrm{cut}(r)v.
$$

The vacuum coefficient of $V$, the odd excitation above the cut
and the physical gap law are available at both thresholds. The
threshold of the tagged application and all conclusions using it remain available
without the supplementary measurements.
