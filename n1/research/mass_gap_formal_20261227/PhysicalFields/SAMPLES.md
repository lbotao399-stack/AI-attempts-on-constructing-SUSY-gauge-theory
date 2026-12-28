# From compact tests and a weak stress identity to the gap

[Statement](README.md) · [Stress conventions](MEASUREMENT.md) · [Reproduction](REPLAY.md)

## Which version to use

The [finite version](LocalBounds/SampleGap.lean#L24) returns one finite set of orthogonal frames. It suffices to supply the indicated expansion on that set. The [direct version](LocalBounds/DirectionGap.lean#L23) assumes the expansion on every such frame and concludes the existence of the gap without exposing an intermediate request. Both versions use the trace-restored physical stress of [the measurement argument](MEASUREMENT.md).

The order of choices matters. The sector, the measurements, the label map, the symmetry action, the scalar vacuum value $v$, its square $\xi\ne 0$ and the quartic primitive tensor are fixed before the finite set is requested. The expansion data include a single finite-part prescription and shared maps $K$, $\mathrm{cut}$, $X$ and $Y_1$. They may depend on their stated parameters. One cannot replace a shared primitive by independently chosen primitives for each test.

## The weak Ward condition

[WeakStress](LocalBounds/WeakStress.lean#L19) compares the brackets of a smeared generator with two operators. The first is the stress charge cut off in space at radius $R$ with a fixed normalized time test. The second is the given translation generator. The hypothesis asks that their matrix elements between every pair of vacuum words agree in the limit $R\to\infty$, for each generator, compact test and translation component.

Here are the steps from that hypothesis to the exact local identity.

1. For an operator localized in the box of radius $r/4$, with $r>0$, conservation and locality [stabilize the bracket](LocalBounds/StressStable.lean). For $R>2r$ and $R\ge 1$ it equals the bracket at radius $r$ with the corresponding [rescaled time test](LocalBounds/StressWindow.lean). This step does not identify that value with the translation bracket.
2. Uniqueness of the scalar limit identifies the two brackets on vacuum words. [WordDetect](LocalBounds/WordDetect.lean) uses Hilbert-space cyclicity and the common-domain adjoint pairing to recover the operator equality on the full smooth domain. No convergence in a graph norm is used.
3. [The converse](LocalBounds/WeakStress.lean) gives equivalence with the local stress law under conservation and cyclicity. Conservation itself follows from the measured mixed block after the metric correction. Normalization of the ordinary translation charge is still required.

## How the field samples enter

[WeakPacket](LocalBounds/WeakPacket.lean) recovers matrix elements of a regular point form by shrinking real compact tests, including their rotations. This underlies the equivalences for [real supercharge variations](LocalBounds/CompactWard.lean) and [rotations](LocalBounds/WardRotation.lean). Both equivalences use the specified regular extension. The original values of an arbitrary form off the energy bands need not have that regularity.

[ParitySamples](LocalBounds/ParitySamples.lean) uses one map from a parity and a multiplet element to an actual field label. Its parity must agree, and its action for every real compact test must equal the specified smear. No linear structure on the label set is required. The [row identities](LocalBounds/ParityRows.lean) and [scalar and unit samples](LocalBounds/ScalarLabel.lean) supply the four [site labels](LocalBounds/FrameLabels.lean). The vacuum value comes from the same even scalar sample. Its nonvanishing is an external input.

For a normalized spinor $z$, [FrameRequests](LocalBounds/FrameRequests.lean#L26) takes a spatial unit vector $w$ with $\mathrm{ray}(z,w)=0$. The finite set is obtained by taking the union of the two lists of relevant frames, with repetitions removed. Each requested [tensor expansion](LocalBounds/TensorExpansion.lean#L44) is for these actual sites. The lemma does not supply a short-distance expansion from locality alone.

This argument still needs a continuum realization of the stated data, the weak Ward normalization and the common collision expansion. The direct version is a sufficient implication. It does not yet instantiate those hypotheses for the interacting theory.
