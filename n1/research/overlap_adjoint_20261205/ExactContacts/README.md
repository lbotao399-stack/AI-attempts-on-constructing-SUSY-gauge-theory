# Exact contacts, the original magnetic pair and the massless overlap measure

[Task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D03.2.2, D04.2 · U04–05 and U14–16 · [U19 application 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)

Operator Li Botao. OpenAI Codex GPT-6 authored the calculations, Lean proofs and verifier. Input `bf46735512cdf9006add96e01a032e548d3d587d`, integrated against `main`. Independent scientific and implementation review pending. No ledger change.

The finite measure is U01/U02, with the adjoint overlap, its smooth collar, its prescribed Berezin order and normalized link Haar. A has four antiperiodic seams. P uses the magnetic seams and the original doubled cover. All comparisons retain the subtraction fixed on A. The target mass is zero. Auxiliary positive masses occur in explicitly quantified identities. [All.lean](All.lean) imports all proofs together with the pinned `GoT.gapOfTheory`.

## 1. Exact range of the contact conversion

The November input is the one-root grouping in §23, Lemma 23.1 of the informal construction, revision `6ca21d98b4022263fd7f2a3de5b5913b8495ee02`. The issue for the present regulator is the return amplitude of two covariant lattice difference strings, including holonomy. The origin of the weight threshold is the first two distinct paths around a square.

* [Thirteen](Thirteen.lean) proves both directions for **every** renormalization and subtraction, engineering dimension through 13/2. The side condition for the finite word identity is at least four sites per axis. The two `ContactIsLower` theorems use zero error. [Inverse](Inverse.lean) uses the quarter turn to change the sign of the contraction. [Nested](Nested.lean) treats deletions beyond the grouped class.
* At weight 14 the two derivative orders in `crossedField 0 1 1 0` obstruct that unrestricted local assertion. For each raw polynomial, site, positive spacing $a$, even side at least four and every real coupling, [Obstruction](Obstruction.lean) gives a positive-gauge-density field where the absolute scalar error is at least
  $$a^{-7}\frac{2000000}{1000002000001}.$$
  The alternating links kill the raw scalar dependence. The ordered scalar keeps the plaquette contribution. [The integrated result](FLUCTUATIONS.md) gives more. For every fixed weight bound, the mean absolute scalar error on the original massless A law is bounded below by a positive constant times $a^{-7}/(\beta+1)$ at every site, for $1\le\beta\le n^2$ and all sufficiently large even $n$. The clover-adjusted candidate at weight 14 attains the matching upper bound. Signed and smeared cancellations remain separate.
* [ChooseMap](ChooseMap.lean), [UniformProjection](UniformProjection.lean) and [Seed](Seed.lean) construct the admissible coefficients for the all-weight result. The projection and simultaneous size restriction are part of the construction. They cannot be deleted at high weight. The word equality includes the induced scalar term. See `Box.rows_same`, `Seed.same_vacua`, `Seed.corr_periodic`, `Seed.common_iff` and `Seed.null_iff` for the two periods, the actual means and the two comparison tests.
* The compatible derivative representatives are constructed in `Seed.derivatives`. The input currents still have to satisfy the half-basis Ward test. [DerivedRoot](DerivedRoot.lean) retains the pressure and selection quantifiers.

## 2. What is positive on P

[FourModes](FourModes.lean) tests a chiral word by the evaluation of the kernel in the specified coordinates. For distinct marks $p,q$ (site and colour), [SpectralPair](SpectralPair.lean) identifies the oriented Gaussian exactly with `twoWeight D p q` for the original magnetic overlap $D$. It is the product of `unitMass D` and the real part of [the minor](MarkedPair.lean) of the orthogonal projection onto the kernel. The first factor vanishes off the four-positive-mode locus. The sum over the second mark gives the first-spin diagonal times the same factor. The full site marginal has mass twice `unitMass D`. These are undivided formulas and include the singular locus.

[AllEven](AllEven.lean) proves `LatticeGap.Xi.FourModes` outright. For every magnetic selection with shift $\varepsilon$ there is $\eta>0$ such that, on every sufficiently large even side $n$, the **closed** entrywise $\eta/n$ neighbourhood of its reference is admitted, has four positive modes and has lower singular bound $\varepsilon/(192n)$ on their orthogonal complement. [The original reading](PhysicalKernel.lean) and `Marked.original_limit` concern shrinking patches with the stated fixed continuum lines and **sector** normalization. [StrictPair](StrictPair.lean) gives strict positivity at every sufficiently late cutoff for each nonzero nonnegative separated pair once the side covers twice the test box. It also proves failure of absolute continuity of the marked law with respect to the massless vacuum law.

[TraceMargin](TraceMargin.lean) replaces the signal by one quantitative problem. At each link field minimize the weighted first-spin trace outside a ball of radius $r$ over its centre, then integrate that minimum. The result is `spread`. For some **fixed** $r,b>0$ one needs

$$b\,\operatorname{Re} Z_{\rm P}(0)\le (Z a)^2\,\mathrm{spread}(n,\beta,r),$$

where $Z_{\rm P}(0)$ denotes `Magnetic.vacuum` and $Z$ is the original scalar renormalization. The comparison must hold on `Rectangles` (one strictly increasing period sequence, arbitrarily late common cutoffs for every initial segment). The reverse bound with an $r$-dependent constant for every $r>0$, eventually in period and then in cutoff, is equivalent to boundedness of **all complex separated pairs**. General separated words on P remain a separate obligation.

[TreeFloors](TreeFloors.lean) counts $3n^4+1$ free links after gauge compensation. [Outside](Outside.lean) proves that for each fixed $K>0$ there is a radius factor $\rho>0$ for which deleting at most $K^{n^4}$ orbit tubes of radius $\rho/n$ preserves both tests. This includes deletion of any one tube whose radius times $n$ tends to zero at fixed period. The shrinking reference calculation cannot supply the uniform margin by itself.

## 3. Determinant sources and a common positive mass

For a nonnegative separated mask, let $f$ be the integrated mixed difference of the four one-chirality source determinants with the square-root magnitudes in [ChiralDensity](ChiralDensity.lean). Writing $x$ for the corresponding undivided pair, [Bounds](Bounds.lean) and [ChiralProfile](ChiralProfile.lean) give, for $0\le z\le1$,

$$32f(z/2)-f(z)\le z^4x\le f(z)\le z^4x+z^5f(1).$$

Configuration by configuration the surviving monomial has degree four with the stated coefficient or degree at least five with nonnegative coefficient. [SingleTest](SingleTest.lean) works at the one strength $n^{-10n^4}$ simultaneously for all separations. The signal and the complex pair bounds each have a two-way test at that strength.

For the ordinary mass deformation $D+m(1-D)$ use [MassScale](MassScale.lean), $m\le n^{-20n^4}/(12n^4)$. For each fixed nonzero nonnegative separated pair and every $q>0$, [RelativePair](RelativePair.lean) proves at every sufficiently late cutoff, simultaneously for all periods covering the test box and $\beta\le n^2$, that the absolute normalized error is bounded by $2q^{n^4}$ times the original real pair throughout the closed interval from zero to this mass. [MassTests](MassTests.lean) proves separate equivalences for the selectable signal, the prescribed `TwistedPair` and all upper tests. [GramLaw](GramLaw.lean) realizes the positive-mass test under a probability measure with the true deformed vacuum density and proves integrability.

[SingularWord](SingularWord.lean) extends the bordered determinant identity across all ranks. [WordVariation](WordVariation.lean) and [AllWords](AllWords.lean) control the **signed**, unnormalized coefficient of arbitrary ordered linear rows on A and P, even for masses between $-1$ and $1$. The price is $\exp(1)$ times the product of the row Euclidean norms and the number of unfilled pairs. This estimate alone would lose the vacuum divisor.

## 4. Normalization on the interacting links

[Volume bounds and derivation](VOLUME.md) gives the two comparisons on A and P and the bound for the marked numerator. For side $n$ and $0\le\beta\le n^2$, the ratio of the A pure gauge mass to the massless denominator improves from the [previous](../../mass_gap_u05_extensive_orders_20261231/README.md) $(C n^{18})^{n^4}$ to $C^{n^4}$. The corresponding P statement holds on all sufficiently large allowed sides. The proof uses an integer determinant at the flat A reference, holomorphic continuation of the actual overlap on both backgrounds, Haar integration and an exact product law for time plaquettes.

The normalized pair now has a linear variation bound $2D^{n^4}m$ times its massless real part. There is one $0<r\le1$ for which every choice $0\le m\le r^{n^4}$ preserves all three tests in [SimultaneousTests](SimultaneousTests.lean). The cutoff threshold may depend on the fixed pair. The estimates do not assume a uniform lower bound on the normalized signal.

## 5. The remaining massless orders

[Logarithmic threshold and finite tables](ORDERS.md) derives a fixed power per insertion for every moment of order $j$ with $n^4\le m j\lfloor\log_2 n\rfloor$, for each fixed $m$ at a fixed physical period. The same estimate holds on absolute slot words. For the remaining dyadic test it suffices to take paths with $j\to\infty$ and $j\lfloor\log_2 n\rfloor/n^4\to0$. A single binomial depth linear in volume works for every word and every factorial-scaled moment, with exponential accuracy. The unconditional zero-free disk has radius $c^{n^4}$. A disk with radius a fixed power of the spacing is still open.

## 6. Finite sampling of the magnetic pair

[Sampling](SAMPLING.md) recovers the P vacuum and every unscaled marked column exactly from one set of positive source strengths. The extraction costs at most $2(12V+1)^9$ times the maximum absolute error for $V=n^4$. One depth linear in $V$ preserves the three physical tests and the sets of simultaneous limits of all separated complex pairs. These are still gauge integrals on the original continuous link space.

## 7. The physical action and energy

[Action bounds](ACTION.md) give one cutoff-independent window for the action deficit per site times the coupling. Removing its complement preserves the signal and separated upper tests. Both massless vacua and the marked law have uniform exponential moments at this scale. The physical energy is exactly the difference of the P and A mean deficits times the original coefficient. A common zero-free disk in the bare coupling has radius a constant times $\beta/n^4$.

## 8. Logarithmic losses and small products

[Product estimates](PRODUCTS.md) give a uniform bound on the mean logarithmic loss for the dimension-seven discrepancy on A. Its zero fibre has zero weighted mass. A common lower cutoff on the product of clipped local measurements preserves the sparse-word criterion, the magnetic lower test and all separated pair bounds. The physical squared traces allow arbitrary complex offsets site by site, including at the flux crossing.

## 9. Variation in the bare coupling

[The energy estimates](THERMAL.md) prove almost-everywhere stability on both vacua at every fixed period. A common cutoff selection accommodates any prescribed multiples of the inverse squared side in the complex bare coupling. At the scale of the reciprocal site count the absolute change of the physical energy vanishes. The original energy choice is invariant under these changes and has an equivalent test using two real values of the partition ratio. The existence of a trajectory satisfying that choice remains open.

[The magnetic pair](MAGNETIC.md) retains all three physical tests under any real displacement with $|t|n^4\le K\beta$ for fixed $K$. A universal $c>0$ works for complex displacements with $|z|n^4\le c\beta$. The numerator and denominator are both zero-free there on sufficiently fine lattices for nonzero positive separated profiles. If $|z|n^4/\beta$ tends to zero, each fixed-period limit is unchanged. The scalar of A and both spacing factors are held fixed.

## 10. Magnetic translations and local exclusions

[Magnetic translations](TRANSLATION.md) reduce both magnetic tests to a single displacement row. The seam signs preserve the original crossing and the Berezin orientation. On both vacua, deleting rough plaquettes based in a window of $|s|$ sites loses at most $C |s|/(\beta t^2)$ of the mass for threshold $t>0$ in the stated coupling range. For the magnetic pair the same ratio controls the absolute discarded contribution under the separated upper test. A ratio tending to zero preserves every fixed-profile complex cutoff limit with both integrals restricted.

## 11. Conditional endpoint and reproduction

`derived_massless` concludes `LatticeGap.Existence ∧ LatticeGap.FinalMassless` from the declared lattice family, disk, `PressureFive`, almost-everywhere condition and `AfterSelection ... FromTests`. The open-mass result also needs the comparison in `FromTestsWithMass`. [The interface](DerivedRoot.lean) quantifies over actual seed data and choices. Its sixteen fields are printed in [the recorded statements](statements.txt). They include field bounds, reflection positivity, rotations, flux, sector and frame limits, charge, expansion, the two Ward conditions, measured law, magnetic signal, periodic estimates, null comparison and common expansion. Field counts describe the interface only.

The full interacting stationary history, the common continuum suppliers and the quantitative original U15/U16 bounds have **not** been constructed here. There is no unconditional physical mass-gap theorem or change to U1. In particular the four-mode theorem does not certify the stationary registration in U14.

See [verification](VERIFICATION.md) for replay, compatibility edits and review boundaries.
