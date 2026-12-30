# What the Lean statements require

The common import is [`XuGap.TransportAll`](TransportAll.lean).
All 237 local names are in `XuGap.LocalIndex`. We use the
actual `ActualU1FiniteRegulator` and the functions `law`
and `indexValue` from the
[one-probe development](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/README.md).
The positive mass identity used there is an identity
of the original ordered Pfaffian, including its contact.

## 1. Supplying the finite hypothesis

For a cutoff $N$ and the lower observation level $s$
put $n=N-s$. In Lean index $j=0,\ldots,n$ corresponds
to physical level $s+j$, so `L n` is the bare test
level and `L 0` is the level giving the fixed bound.
The directions of the sampling and of the induction
are from $n$ down to zero.

| Object | Intended value in the application | Checked consumer |
|---|---|---|
| `μ`, `base` | The joint probability at probe mass $M$ and projection to the bare links, with `MeasurePreserving` onto `law r M` | [`segment_mass`](TransportSegment.lean), [`actual_window`](TransportProbe.lean) |
| `Mark` | One local cost, cap and positive multiplier in the exponential | [`price_of_log`](TransportMark.lean) |
| `Level` | A finite indexed list at this mesh, with a common loss exponent | [`bad_level`](TransportLevel.lean), [`pay_indicator`](TransportCosts.lean) |
| `Receipt` | At $x=\log(1/a_{s+j})$, at most $D e^{4x}$ tests with exponential expectations at most $e^{x/20}$ and the stated rates | [`receipt_bill`, `receipt_debit`](TransportRate.lean), [margins](TransportMargins.lean) |
| `Tests` | The increasing lower bound $x_j\ge x_0+j\log3$ and the geometric sum condition for probability loss at most $1/2$ | [`levels_funded`, `half_mass`](TransportScale.lean), [depth sum](TransportDepth.lean) |
| `chain` | For a history, sets of possible signed indices at all levels with adjacent inclusion on good tests and a bound at the bottom | [`chain_of_steps`, `local_to_segment`](TransportIntegers.lean) |
| `sampleBounds` | Both signs of the phase samples at the probe | [`phase_cap`](TransportSeparate.lean) with [the explicit sample count](TransportAngles.lean) |
| `fourRays` | The fixed residual evaluations at the physical mass with the same quadratic and suppression $u$ | [`actual_moments`](TransportProbe.lean) |
| `edgeTests` | At each requested mass the two evaluations with displacement $\pm\log(M/m)$ | [`all_sectors`](TransportSectors.lean) |

Here $D$ in the site count is independent of the tolerance
in `sampleBounds`. In `tag` use the first alternative for
the raw Wilson cost or the full clipped cost. For a
separate strong test put the factor $t$ **in the cost**
and use the second alternative. For the noise put
$\sum\xi_b^2$ in the cost and take the coefficient
$\theta_{\rm noise}\kappa_{\rm noise}/2$ in the second
alternative. Charge a noise cost at the output mesh.
The rate comparison uses the inverse coupling of that
draw. Each adjacent inclusion may use both levels' tests.

In the written comparison, on a good level take the
singleton given by the signed factor $\pm4$ times
the comparison Chern number. At a failed level its
value can be arbitrary, since the corresponding
conditions are guarded. The uniform threshold makes
the implications hold simultaneously, including all
the intervening changes of units. The Lean statement
requires a pointwise existence of sets, almost
everywhere. It uses no measurable choice of bundles
or of intermediate signed indices. The measurable
quantities entering the estimate are the original
window indicator and the actual exponential weights.

## 2. The two conclusions

[`Experiment`](TransportUniform.lean) is the precise
list at one cutoff for the fixed-ray theorem. Each
history space can be different. For a sequence of such
data [`verified`](TransportConclusion.lean) assumes
existence eventually, $\kappa>0$, $D\ge0$ and
$\beta_N\rho_N\to0$. [Physical](TransportPhysical.lean)
and [Power](TransportPower.lean) handle the actual
units and a finite smallness test. [Regime](TransportRegime.lean)
and [Consequences](TransportConsequences.lean)
give the asymptotics, including the probability of a
nonzero index. The rate has the inverse coupling
**squared** after division by the physical mass squared.

There is also [a fitted version](TransportFitted.lean)
using `(R i).beta + 2*c`. The equalities of
[Bare](TransportBare.lean), [Law](TransportLaw.lean)
and [Sea](TransportSea.lean) keep the full collar,
including its zeros, on the exact gauge and normalized
fermion law. The shifted coefficient with the remaining
collar is an algebraic rewriting. The proof does not
select a new gauge ensemble or determine the collar
slope.

[`from_probe`](TransportSectors.lean) uses
[the window lower bound](TransportProbeFloor.lean),
[the separate real parts](TransportSeparate.lean) and
[the moving powers](TransportMoving.lean).
[Maximal](TransportMaximal.lean) integrates the
absolute exponential and [PowerTail](TransportPowerTail.lean)
bounds every integer threshold. This theorem does not
assume smallness of $m/M$ beyond $0<m\le M$.
The extension from real parts to complex coefficients
in [Sectors §4](sectors.md) uses the written analytic
argument.

## 3. Parts of the marked calculation

The following additional lemmas are checked as roots
of their own. They justify algebra, inequalities and
normalization used in the written proof. They are
**not** a formal instantiation of that proof on
the simultaneous input arrays.

* [Row](TransportRow.lean), [Startup](TransportStartup.lean)
  and [Reserve](TransportReserve.lean) separate the true
  strong contribution and the weak metric.
  [Labels](TransportLabels.lean) and [Emission](TransportEmission.lean)
  are for the separate prescribed-label option.
* [Commutator](TransportCommutator.lean) and
  [Balance](TransportBalance.lean) give the matrix
  identity in (30). [Price](TransportPrice.lean),
  [Fluctuation](TransportFluctuation.lean) and
  [Cross](TransportCross.lean) treat the exponent
  regrouping and the mean residual.
* [Covariance](TransportCovariance.lean) uses an
  approximate normal equation. [Marginal](TransportMarginal.lean)
  restricts the covariance to all used columns.
  [Gaussian](TransportGaussian.lean) and
  [Density](TransportDensity.lean) prove the diagonal
  product integrals on Lebesgue and Gaussian measures.
  [Holder](TransportHolder.lean) and [Tilt](TransportTilt.lean)
  use the $32$ and $32/31$ norms. Diagonalization and
  the spectral estimates on the actual selected data
  are applied in the written proof.
* [Iteration](TransportIteration.lean) sums the
  successive prices and emitted scalar costs.
  [`Ledger`](TransportNormalization.lean) specifies
  the remaining bounds, including equality of
  numerator with the normalized expectation times
  denominator. [Records](TransportRecords.lean)
  accepts either such a derivation or a direct
  exponential estimate for each test.

## Boundary

Lean does not construct the actual simultaneous
`Tests`, the bundles witnessing `chain`, the signed
analytic estimates, or `Experiment` for the physical
sequence. In particular `chain` is a substantive
hypothesis even at a single cutoff. The weighted
tree sums and compactness arguments are research
arguments to be reviewed separately. The proof does
not inhabit `LatticeGap.Final` or any unconditional
mass gap statement.
