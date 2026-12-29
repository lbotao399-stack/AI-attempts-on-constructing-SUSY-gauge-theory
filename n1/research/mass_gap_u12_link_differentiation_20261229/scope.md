# Scope and inputs

## Which theory enters

The link arrays, SU(2) group, adjoint colour matrix, plaquettes, seam,
Wilson sign, charge, massive matrix, original Majorana Gaussian and
field words are the ones in
[ActualFiniteSU2OverlapU01](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean).
The finite regulator and normalized occupied read come from the original
U01 and U02 chain. [inputs.json](inputs.json) records the path, Git blob,
SHA-256 and audit count for every imported source outside this package
at revision `2a99be2de6cea0c57f0409e01b36778a66a3fb76`. No draft PR is an input.

In particular the contact rules operate on the original centered source.
The actual gauge derivative is not an auxiliary matrix variable left free
in the final statements. [WardAxes](WardAxes.lean) chooses a single physical
bond and [WardUndivided](WardUndivided.lean) takes the derivative of the
actual overlap. The spin algebra from the [native Ward package](../mass_gap_u12_native_measured_ward_20261229/README.md)
is instantiated with the original Clifford and Wilson data. That package
also treats other topics. Only its dependencies in the manifest are used.

## Which inputs still have to be exhibited by an application

* Choose a regulator $r$, list $l$, prefix $Q$, exterior follower $x$,
  direction $g$, scalar $c$ and external data $f,v,b$ on its one array.
  The skew birth is shared. Repetitions and common endpoints are allowed.
  Every occurrence of a moving term must use the same data and derivative.
* For the undifferentiated odd equation the covered rows have a continuous
  representative agreeing on $\{w\ne0\}$. See
  [SourceDomain](../mass_gap_u02_finite_measure_20261228/SourceDomain.lean).
  For the mixed equation use `Smooth`, `TestPath`, `Travels` and scalar
  `Along` as stated. These sufficient conditions include constant tests
  and the displayed closures under row products, Dirac action and
  multiplication. They are local on the Wilson ball. A general Borel
  branch selector does not satisfy them automatically.
* In [WardClassRead](WardClassRead.lean), the signed-index restriction is a
  conclusion proved using the continuous trace. It is a special event.
  Finite partitions in [WardLinks](WardLinks.lean) only decompose the
  underlying integral. Differentiating the indicator of another event,
  or proving a weak derivative across a switching hypersurface, requires
  additional analysis.

## Remaining analysis

The separate ordinary, equation, transport, pair and gauge hits in
[the ordered contact source](../overlap_adjoint_20261205/overlap_separate_mixed_contacts_dec29.md)
motivate the equations here. The spin action is an actual polynomial change
of the weighted measure. The proof does not construct all coefficients
of the physical breaking in
[the measured coefficient source](../overlap_adjoint_20261205/overlap_breaking_measured_coefficients_dec29.md).
It also leaves open the uniform bounds and contact subtractions for every
root, the passage through the prescribed history, the physical scaling of
the currents and fields, and the joint continuum operator identities.

Fixing a signed index does not establish the full axial anomaly, its
local form or a topological classification of all admitted fields.
The local and global claims in
[the anomaly source](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md)
require more inputs. No assertion here supplies uniform control as the
lattice is refined, a sector construction, all four physical supercharges,
or a positive limiting spectral threshold. The
[XuGap completion requirements](../mass_gap_formal_20261227/COMPLETION.md)
are unchanged.
