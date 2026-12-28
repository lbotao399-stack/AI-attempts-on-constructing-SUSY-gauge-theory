# Passing to the fields distinguished by compact tests

[Statement](README.md) · [Samples](SAMPLES.md) · [Reproduction](REPLAY.md)

Distinct field vectors can induce the same operator for every compact test. This matters when deriving the two chiral field transformation laws. Testing with the physical charges gives equality of the measured operators. It need not give equality of the vectors in the initial label space $V$.

## The null space

For the given encoding let $N$ be the common kernel of the maps
$$
 b\longmapsto M.\mathrm{smear}(\mathrm{encode}(f),p,b)
$$
for compact real $f$ and both parity choices $p$. In [SlotDetect](LocalBounds/SlotDetect.lean#L31) these are equalities of actions on the common domain. The vanishing of a single vacuum column would be insufficient. [Paired detection](LocalBounds/SlotDense.lean#L32) uses the two sides of the domain, the actual adjoint pairing and the physical cuts. It does not require every Lorentz operator to preserve the domain.

The action on $V$ and its [covariance on compact tests](LocalBounds/SlotSmear.lean#L30) are supplied. The action used on field slots involves the transpose of the spin matrix. Covariance gives invariance of $N$. The mixed supersymmetry identities and tested derivative and charge actions let the [multiplet descend](LocalBounds/SlotQuotient.lean#L37) to $V/N$. Its compact measurements separate classes by construction. The [spin action](LocalBounds/SlotAction.lean) descends on the same quotient.

The Hilbert-space dotted-charge law, its [adjoint](LocalBounds/SlotCharge.lean) and the graded brackets give the two transformation laws [modulo the kernel](LocalBounds/SlotFields.lean). They therefore give the needed column identities on the quotient. [Polarizing the mixed relation](LocalBounds/SpinSlotAction.lean) recovers the derivative transformation. No independent transformations of the two charge actions on $V$ are required.

## Returning to the same measurements

* [Changing representatives](LocalBounds/SlotLabels.lean#L45) preserves the compact action and the regular point form. [Frame transport](LocalBounds/QuotientFrame.lean#L32) uses the original four labels, including the centered scalar.
* [Stress and current transport](LocalBounds/QuotientStress.lean) preserves the mixed block and axial readout. With both realizations of the same currents, [primary_values](LocalBounds/PrimaryValues.lean#L32) identifies the two projected values on every positive cut. This is why the zero at $2d$ in the final statement is for the original multiplet.
* The [finite formulation](LocalBounds/ObservableGap.lean#L27) gives a finite set and the test relations on it. The quantifiers in [measuredRequests](LocalBounds/MeasuredRequests.lean#L29) put this selection before the common expansion data. For each selected frame the expansion must apply to the actual site constructed from the relations. The conclusion about the gap follows once those data are supplied.
* In the [direct formulation](LocalBounds/GeneratorGap.lean#L24), every generator must be covered by a parity sample. In that case [the Ward calculation](LocalBounds/SampleWard.lean) and [the rotation calculation](LocalBounds/SlotSmear.lean#L46) recover the compact variations and rotations used in the finite formulation. The direct theorem requires expansion data on all orthogonal frames. Coverage is an extra hypothesis of this route.

The quotient concerns the field vectors only. The original vacuum sector, translations, joint spectral measure and physical energy cuts remain fixed. These reductions do not build an interacting field system or establish nonvanishing of the scalar parameter.
