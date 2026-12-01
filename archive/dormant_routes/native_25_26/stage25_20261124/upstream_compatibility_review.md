# Compatibility with the new main revision

Main advanced during the stage-25 work from
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73` to
`918102f0e7b1760d0ef2eda197b018b5b2d87963`.
The new `center_axial_response.md` and the additions to
`supercurrent_channels.md` have been read independently. Their two
companion programs were run successfully on the isolated verified
snapshot. The native reconstruction, gap, and heat-input files used by
the stage-25 proofs did not change.

## What the new main adds

For a closed center-background plaquette sign field, the exact massive
partition-function response is

$$
\frac{Z_{-m}(\sigma;g)}{Z_m(\sigma;g)}
=(-1)^{b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}}.
$$

The argument identifies the center obstruction with the adjoint bundle,
uses the adjoint index modulo four, and retains the signed Majorana
mass continuation. Quaternionic kernel parity gives the same sign.
For the two-flux background, main also constructs a nonzero
unnormalized single-bilinear amplitude at sufficiently fine finite
cutoff. Its continuum magnitude remains uncontrolled. The massless
source-free partition function in that background is zero, so this
amplitude is not divided by that partition function.

The new separated bare-supercurrent test has only two gluino
insertions in the original center-trivial measure. Nonzero topological
charge requires at least four zero modes; noninvertible charge-zero
fields also have at least four by quaternionic pairing. Consequently
both this numerator and the source-free denominator receive only the
charge-zero contribution. **Relative charge-one normalization is no
longer an obstacle for this particular current test.** It remains an
obstacle for the separate chiral/topological amplitudes.

The resulting current identity reduces its divergence to the
gauge-force correlator with coefficient exactly `+2`. It does not set
that correlator to zero. The new localized Haar identity handles the
admissibility boundary explicitly and gives a specified-link gauge
contact normalization tending to `3/2`, with the stated bound
`C/(log N)` for bounded gauge tests in lattice units.

## What still needs proof

The cutoff-boundary estimate applies to a specified link and a bounded
gauge test. Substituting the fermionic spectator, multiplying a force
by `g^(-2)`, summing over physical supports, or rescaling fields requires
additional estimates. A fixed-cutoff Pfaffian-minor bound ensures the
massless current identity exists; it does not provide a bound uniform
as the cutoff is removed. Renormalized current mixing, contact terms,
the limiting Ward identity, and the supercharge algebra remain open.

These changes are compatible with the native source module: that
module retains every coarse zero mode and never uses a coarse
inverse. They are also compatible with the native determinant module,
whose input operators and heat prescription are unchanged. The Wilson
positive-reconstruction route remains separate; no anomaly or
chirality statement is transferred to it by this comparison.

## Verification and accounting

`center_axial_response.py` passed all 64 center-flux choices on the
`3^4` lattice, their changed edge lifts, cube identities, slice fluxes,
index parity, and quaternionic rank checks. `supercurrent_channels.py`
passed its proper-rotation tests, all forty curvature-jet checks of the
coefficient `+2`, the two inverse identities, and the Haar contact
checks. These are finite exact certificates; they do not certify the
bundle sampling or continuum analytic arguments.

No additional stage-25 credit is assigned to these upstream additions.
The frozen target result remains `(10,7,6,0,2,0)`, totaling `25`, with
continuum and supercharge credits still zero. The stage-25 additions
can remain stacked on the preceding research branch while preserving
these main changes on merge.
