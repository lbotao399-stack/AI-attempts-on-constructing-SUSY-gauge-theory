# Exact low reconstruction and finite-range readings on the same sea history

**Two consequences of one exposure estimate.** At the original moving
observation of [Angle (5)](../overlap_adjoint_20261205/MovingObserver/angle.md),
a small loss of norm holds on an entire low spectral subspace. It gives
two different ways of reading a microscopic source from the measurement.

* [Exact](recovery.md). One bounded linear map through the **uncut**
  normalized output reproduces every low vector, including tied and
  zero eigenvalues. It preserves the actual measurement even on a failed
  history. Its constant is optimal even against nonlinear recovery in
  the model-error estimate below.
* [Finite range](local.md). One fixed list of additions and products uses
  the original output and a polynomial filter. It needs no Gram inverse,
  good-set test, spectral decomposition or rank decision. The number
  of updates is logarithmic in the inverse spacing. For every prescribed
  power of the spacing, the low error can be made smaller than that
  power while the physical propagation radius tends to zero.

## What this gives for measured words

Write $a=a_N$, $y=x_N$, $h=a^{1-1/512}$, and $m=a\rho>0$.
Use the plateau, history, exceptional probability and physical row
estimates in the [moving-observer argument](../overlap_adjoint_20261205/MovingObserver/README.md).
The first map fixes the subspace through height $h$. The second works
through $h/2$ with the stated small error. Both use a single map for
the entire draw. This includes ordinary rows selected after seeing the draw.

[Measured lines and joint tests](measured.md) gives the absolute
comparison, with the sum over every height tuple **inside** the
expectation. For fixed physical support, period and degree, the cost
on either construction is eventually at most $a^{1/1024}$ on the
prescribed finite lists after the common onset is increased. The
original signs, incident derivatives, births and fine unit terms stay
in place. The estimate controls the **change**. A uniform absolute
bound on the original critical-height sum remains open.

[Flat spectra and perturbations](flat.md) gives a separate deterministic
calculation on the actual antiperiodic torus. This includes compatible
commuting holonomies and varying smoothing orders. It distinguishes
the full Gram from the Gram after a low cut.

## Proof map

| Lean entry in `XuGap.SharpLow` | Conclusion |
|---|---|
| [Exposure.gram and Exposure.visible](SharpLowSelection.lean) | The original path deficit implies both a raw lower bound and a bound on the lost subspace |
| [Visible.physical](SharpLowGap.lean) | Kinetic floor on the whole kernel of the retained map in physical units |
| [angle_iff_right](SharpLowSharp.lean), [minimax](SharpLowMinimax.lean), [Angle.unique](SharpLowOptimal.lean) | Exact reproduction, best constant and the unique nearest compatible reading in high-mode norm |
| [original_transport](SharpSeaMain.lean) | One Borel reconstruction, its event, the hidden floor and the integrated two-end comparison |
| [Exposure.budget](SharpLowRawPhysical.lean), [iterative_transport](SharpSeaRawMain.lean) | Raw finite iteration, both costs, preserved wave normalization and actual sea integral |
| [raw_range](SharpLowRawRange.lean), [iteration_transport](SharpLowRawSymmetry.lean) | Range from path and filter radii, covariance under linear and antilinear frame changes |
| [joint_mean](SharpSeaJoint.lean), [Paid.signed](SharpSeaReceipt.lean) | A measurable majorant for joint tests and an integral bound for measurable signed readings |
| [stability](SharpLowDrift.lean) | Comparison with a reference estimate using only drift on the tested subspaces |

[Replay and pins](replay.md) separate the 83 Lean modules from the
analytic arguments and exact finite tests. Start with
[the original observer](../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07PhysicalObserver.lean)
and the [previous moving proof](../overlap_adjoint_20261205/MovingObserver/formal.md).
The latter obtains an energy-weighted reading, exact on the kernel.
Here a different choice of objective gives exactness on the closed low
interval. The iteration gives an alternative with a controlled range.

## Scope

One adjoint Majorana, periodic $SU(2)$ links, four antiperiodic spin
directions, zero angle, trivial imposed center and positive sea mass.
The finite theorems are implications on the original normalized
experiment. The geometric, action, pressure, concentration, trajectory
and row inputs for the asymptotic application are those of
[the earlier analysis](../overlap_adjoint_20261205/MovingObserver/README.md),
including its cited November manuscript and adjoint inputs. They have
not been discharged in Lean here. The polynomial filter construction
and flat estimates are mathematical arguments outside Lean.

The output rank may diverge. There is no conclusion for an arbitrary
fixed coarse roster, no full regular or forced integration proof, and
no unconditional mass gap. The estimates are taken at positive mass,
with the cutoff limit first and then the selected period limit. They
do not assert a sharp source comparison at identically zero mass.

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U1.U07 with U08–U09 applications.
Li Botao, operator. OpenAI Codex GPT-6 /root, AI author, 29 December 2026 UTC.
Observer input `af6c3a31a418c3cb5db46b4435b4d54227b8d883`. Measured input
[18406fd0](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/18406fd028a7b05ea74ceade39e4985f20850085/n1/research/mass_gap_u12_original_link_ward_20261229).
No change to scores or the unconditional statement.
