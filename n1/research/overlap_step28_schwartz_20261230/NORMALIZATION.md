# What fixes the three coefficients?

[Construction theorem](CONSTRUCTION.md) · [Reference](REFERENCE.md) · [Ward equations](WARD.md) · [Verification](VERIFY.md)

The [six-reading theorem](CALIBRATION.md) now removes the reference
hypothesis for identifiability. This page also derives the formulas
for an independently prescribed reference when it is available.

Two realizations with the **same ordered two- and three-point
tables** and a common nonzero second-current reference have the same
triple $(z,y,w)$ up to a unique phase. The realization on each side
must satisfy the stated charged-law hypotheses. The phase convention
$w>0$ makes the coefficients unique. Both the statement and the proof
allow different regulator sequences, vacuum probability spaces and
Hilbert spaces on the two sides.

The exact statements are [`Born.identified`](ChargeLimit/BornIdentify.lean)
and [`Born.unique_positive`](ChargeLimit/BornFixed.lean).
This is identifiability **among realizations**. Equality of the
two low orders is the only comparison between them. Each realization
carries its own hypotheses at all orders. The theorem does not
infer the remaining Schwinger functions from these two tables.

## Assumptions and notation

* [`Ordered.ChargedLaw L z y w Interacting`](ChargeLimit/WardModels.lean)
  includes the signed limits of the actual regulator sequence $L$,
  the word bounds used for averaging and a probability law of
  interacting Wightman sectors satisfying `Paper.Supersymmetry`
  with the same three complex coefficients. The sectors can have
  different field domains. This hypothesis is stronger than merely
  requiring some triple in each sector.
* The two agreements `Agrees L.table K.table 2` and
  `Agrees L.table K.table 3` are equalities on compact
  time-ordered tests for every label choice at the stated order.
  In particular these compare no coincident-point prescriptions.
* A [`Witness`](REFERENCE.md) is a single ordered two-point
  profile $q$ with $m_T\ne0$, using the fixed spectator and spin
  specified there. It is enough to assume it on the first table.
  Write $d=-m_S/m_T$.

The derivation below works with the literal charge and field
relations. The common ground for comparing the two Hilbert
realizations is a list of scalar moments.

## Two identities in one sector

Let $B(f)$ be the upper bilinear, $\Omega$ the vacuum,
$u=B(f)\Omega$ and
\[
 v_\alpha=\sum_{\rho,\sigma,b}
   (\gamma^\rho\gamma^\sigma)_{\alpha b}
       (F_{\rho\sigma}\lambda_b)(f)\Omega .
\]
Here the gamma matrices are the **Minkowski** `Paper.diracGamma`,
$\alpha=0,1$ and the sum includes both orientations. The Hilbert
inner product is linear on the right. The two transformation
laws, adjointness and the vacuum equations give
\[
 Q_\alpha u=w v_\alpha,\qquad Q_\alpha^*u=0 .
\]
For the second identity, test against an arbitrary field-domain
vector and use the lower bilinear with conjugated profile.
[`charge_upper` and `adjoint_upper`](ChargeLimit/BornBilinear.lean)
use density. They involve no product of the unbounded charges on
the original domain.

For compact $f$ and each $\alpha$, set
\[
 H=\langle v_\alpha,v_\alpha\rangle,\qquad
 E=\left\langle u,\sum_\mu
   2\sigma^\mu_{\alpha\alpha}\,i B(\partial_\mu f)\Omega
     \right\rangle .
\]
The diagonal mixed algebra and the
[translation derivative](ChargeLimit/FieldDrift.lean) yield
\[
                 E=|w|^2 H .
\]
[`energy_identity`](ChargeLimit/BornResponse.lean) checks the
factor two and the momentum sign. Both sides use two fields.

If $\operatorname{supp}f$ is contained in the closed ball of
radius $n$, let
\[
 C(z,y)=\langle v_\alpha,
    [J^3_\alpha(z,y;h_{2n+3}),B(f)]\Omega\rangle
\]
with the [fixed clock and standard spatial cutoff](ChargeLimit/Profiles.lean).
The [radius lemma](ChargeLimit/Radii.lean) and
[weak action](ChargeLimit/WeakAction.lean) give
\[
                   C(z,y)= w H .
\]
The commutator is at a single finite radius in the **continuum**.
This statement does not require exact supersymmetry at finite lattice
spacing. [`action_value`](ChargeLimit/BornValues.lean) is its
three-field scalar version.

If the connected bilinear two-point function is nonzero, at
least one $v_\alpha$ is nonzero for some compact $f$. Otherwise
both charges kill $B(f)\Omega$ for every compact $f$. The mixed
algebra then kills all mixed momentum forms on these vectors.
[Translation invariance](ChargeLimit/Invariance.lean) and vacuum
uniqueness would make each vector a multiple of $\Omega$,
contradicting [connectedness](ChargeLimit/Connected.lean).
[`response_countable`](ChargeLimit/BornResponse.lean) gets the
witness from a countable dense family.

## Averaging and comparison at exact order

[`homogeneous`](ChargeLimit/BornLength.lean) is the span of compact
field words of **exact** length. Taking
[adjoints](ChargeLimit/BornAdjoint.lean) preserves the length
and multiplication adds lengths. In particular
[`normWord` and `derivativeWord`](ChargeLimit/BornWords.lean) have
length two and `actionWord` has length three. Lower orders do
not enter these expansions.

Write $H,E,C$ also for the vacuum means. [`mean_response`](ChargeLimit/BornMeasured.lean)
proves there is a single $\alpha,n,f$ with $H\ne0$. If every
mean were zero, positivity of the sector norms and countability
would give a sector in which every member of the test family
vanishes. This uses no positivity for the microscopic signed measure.
[`mean_energy` and `mean_action`](ChargeLimit/BornMeans.lean)
preserve both identities because the coefficients are common.
No measurable choice of charges is made.

[`observe`](ChargeLimit/BornObservation.lean) assembles the conclusions.
The auxiliary functional on compact words is used only on its
prescribed degrees. Each scalar can be read from a finite linear
combination of the corresponding boundary moments of the table.
[`extraction`](ChargeLimit/BornExtraction.lean) chooses an expansion
independently of the coefficients and of the probability law.
This is a mathematical extraction in Lean, with classical choice.
The analytic continuation of ordered data is an exact operation
here. No numerical stability for noisy measurements is asserted.

[`AtOrder.compare`](ChargeLimit/BornAgree.lean) proves that the two
realizations give identical readings at every compared order.
Agreement at order two gives identical $|w|$ by $E=|w|^2 H$.
Conservation gives $y=zd$. The coefficient $z$ is nonzero, since
otherwise both coefficients vanish and the current would be
[trivial on the specified compact test](ChargeLimit/ActiveTile.lean).
If the second coefficients are $z'=pz,\ y'=py$, comparison at
order three gives
\[
 w'H=C(z',y')=pC(z,y)=pwH .
\]
Thus $w'=pw$ and $|p|=1$. The phase is unique since $w\ne0$.

For a **single sector** with a witness for its own table, the
[operator result](ChargeLimit/BornUnique.lean) assumes only a
nonzero connected bilinear function in addition to the Wightman
and supersymmetry hypotheses. It gives $Q'=pQ$ and
$Q'^*=\bar p Q^*$ on the original domain and equality of the entire
structures if $w'=w$. It does not identify vectors in two unrelated
Hilbert spaces.

## Removing the undetermined constants in a test

Use any measured $H\ne0$ and any witness $q$. The formulas
in [`BornFormula`](ChargeLimit/BornFormula.lean) are
\[
 w_0=\sqrt{\operatorname{Re}(E/H)},\qquad
 z_0=w_0 H/C(1,d),\qquad y_0=z_0 d.
\]
The square root uses its nonnegative branch. On a charged law
$C(1,d)\ne0$ and $w_0>0$. [`rotate`](ChargeLimit/BornRotate.lean)
implements the common phase on the actual charges, and
[`reconstruct`](ChargeLimit/BornNormal.lean) gives a charged law
with exactly these coefficients and the same lattice limits.
The [uniqueness theorem](ChargeLimit/BornFixed.lean) applies to
different successful auxiliary tests.

Finally [`FixedTest`](ChargeLimit/BornTarget.lean) uses the fixed
witness and checks the scalar `WardLimit` with those coefficients.
Given that witness and the [separated bilinear estimates](ChargeLimit/SeparatedSD.lean)
for a compact negative-time profile with nonzero integral,
`fixed_iff` proves equivalence to the existence of a triple passing
`WardLimit`. `FixedTest.construct` implies `Paper.SuperYangMills`
under the same bilinear estimates. This removes the choice of
three complex parameters. The signed limits, the remaining Ward
tests and the bilinear estimates still require proofs.
