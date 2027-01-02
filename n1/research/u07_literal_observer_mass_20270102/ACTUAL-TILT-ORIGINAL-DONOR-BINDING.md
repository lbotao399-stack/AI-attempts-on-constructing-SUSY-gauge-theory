# Original finite donor instantiation of the actual tilt and history receiver

This is a source-by-source audit at the original inspected main
tree 45ce40323324dbb3897467e97e394b13cbe824d3. It identifies
the exact finite physical antecedents of ActualTiltSource,
ActualTiltGeometry and the pending ActualTiltSea against the
original admitted U01/U02/PositiveHistory and MovingActual.
The previous 4.19 receipt and 4.32 isolated leaves are
different verifier runs. We do not claim a fresh replay of the
whole original package or a completed U07 typed native chain.

## 1. Same physical state and source order

As already proved by the source comparison in ACTUAL-INDEX-FOUR,
the 4.19 U01 ActualFiniteSU2OverlapU01.lean blob
9287938d111acdb9cd5f71a1e66870e27af6f243 and the actual
4.32 donor occupied-reference/src/XuGap/ActualFiniteSU2OverlapU01.lean
blob 387f776c46101b6a23d1dc074ed084261e0468b5 differ only by
removing the outdated Matrix import. Their definition and
theorem bodies are identical. In particular these are the same
fundamental SU2 Config, all four exact antiperiodic spin signs,
literal Site/Slot order, physical gaugeDensity and linkMeasure,
massive U m = m+(1-m) overlap U and actual ordered vacuum.
The literal original finite regulator has the even microscopic
side n as in its original geometry; use its original r.beta
and r.geometry.n, not the hard2 reference gauge side or a
different lattice family.

The previous strict NativeBinding, ActualMassRow,
ActualMassPolynomial, ActualTiltSource and ActualTiltGeometry
receipts bind the actual finite definitions to the newly
verified finite leaf statements. The following original
finite hypotheses used by them have exact original suppliers:

| Hypothesis on original admitted U | Original declaration and module |
|---|---|
| Norm of slack(wilsonH U) <= 1023/1024 | ActualU1AdmittedPolarityU01.actual_slack_admitted, U01 admitted-spectral |
| D*D=DD*, D*D=(D+D*)/2 | ActualU2GWAlgebra.actual_overlap_normal, actual_overlap_circle, U02 original-denominator |
| IsUnit(D_m) for m>0 | OriginalMeasure.massive_unit, finite-measure/MassInvertible.lean |
| (CD_m)^T=-(CD_m) | ActualU2AdmittedSkew.actual_majorana_skew, U02 original-denominator |
| Actual vacuum real on admitted U | OriginalMeasure.vacuum_real, finite-measure/OrderedReality.lean (even n) |
| Positive original weighted vacuum on admitted U, zero weight off support | OriginalMeasure.positive_mass_weight, nonnegative_mass_weight, finite-measure/SignedWeights.lean |
| Strictly positive original massive denominator | OriginalMeasure.massZ_pos, finite-measure/PartitionIndex.lean |

The first is a Wilson sign-series slack bound, not a physical
Dirac spectral gap. The massive invertibility theorem does
not assume a massless inverse; its proof writes D_m as a
positive scalar times 1 minus a strict norm contraction for
m>0. The skew and reality results concern the literal
Majorana ordered orientation, not just positive determinant.

The new strict Geometry leaf proves continuous physical
weighted constantWord and exact face amplitude without
needing pointwise off-support inverse. The original
SignedWeights.mass_weight_continuous and mass_integrable
supply the corresponding physical weighted-vacuum input
in the same actual regulator. The positive finite
denominator uses only the given Haar full support, the
weighted vacuum nonnegative, strict positive at identity
and continuous; the actual positive m is the same m=a rho.
This binds the original physical positive weight and
denominator, not a new uniform lower bound as n grows.

## 2. The exact original raw ordered two-source word and centered row

Original PositiveHistory/SeaRecursion.raw_step at k=0,
first row u=charge *v e_i and last row v=e_i gives

```
fieldWord U m 2 [charge *v e_i, e_i]
 = ((e_i v* ((massive U m)^(-1) * (-charge))) . (charge *v e_i))
      * vacuum U m.
```

The literal original extendTest first appends u and then v;
the empty earlier list contributes no earlier replacement
term. This is exactly the hraw premise of the strictly
replayed marked_raw_source_matching in ActualTiltSource,
not a sign choice read from a normalized propagator.
Original charge_inverse and the new strict charge column
identities both give (-charge)*charge=1 on the original
native Slot ordering. The strictly replayed matrix/raw
centered proof therefore yields the same undivided
real contact-subtracted numerator

```
Z(site i) Re(fieldWord([Ce_i,e_i])-vacuum)
 = m(1-m) Re(vacuum) Z(site i) ||e_i K_m||^2
```

for 0<m<1, with K_m=(1-D)D_m^-1. It uses the exact real
vacuum donor above. The proof of both partner row equalities
is within each of the two ordered Weyl pairs; it does not
identify different chiralities or assume one of them small.

The original PositiveHistory/SeaCentered.centered is
definitionally (1-overlap U)*(massive U m)^(-1);
PositiveHistory/SeaNorm.rowSize is exactly
sqrt(sum over all original Slot norms squared).
MovingObserver/MovingTrace.marked is precisely
Z i.1 * rowSize (Pi.single i 1 v* centered U m)^2.
These bodies are identical to centeredActual,
literalRowSize and literalMarked in the new strict
ActualTiltSource (apart from their names), on the same
original finite matrix convention. Thus no separate
measured row identification or field-dependent renormalization
is needed at this finite recipient. In particular the
original h_i moment and its strict marked numerator use
the same color and spin coordinate with no powers of a.

## 3. One original sea and exact receiver arguments

Original finite-measure/SignedWeights.massWeight is exactly
gaugeDensity r.beta U * (vacuum U m).re;
PartitionIndex.massZ is exactly the real part of the actual
same denominator. Their definitions are identical to
physicalMassWeight and physicalMassZ in ActualTiltSea after
instantiating r.geometry.n and r.beta.

PositiveHistory/SeaHistory.sea is exactly
nu.withDensity (ofReal (massWeight(links)/massZ)).
By ACTUAL-CHRONOLOGICAL-HISTORY-SEA the normalized original
raw finite history law nu has exact Haar base marginal and
measurable links. Thus the original SeaHistory.history_integral
and sea_probability give the same normalized positive sea
(as does the pending ActualTiltSea receiver when replayed).
On its admitted support the original weighted raw reading
and centered mark use that same one positive Pfaffian.
No additional normalization is introduced by the new
actual integrated finite mark or by an exceptional event.

For original MovingActual.actual_selection the finite
arguments are the original actual residual stage
m=a rho with rho>0, m<1; actual h=a^(511/512)>0,
b=R>0 and W true sum of original waves; same Z from
literal deterministic strong-face roster; and nonnegative
r=a^(2+1/64), M=a^(1/256), with m²<=h²<=1/2 at the
late original onset. The actual finite path product carries
every original ordered path/tail/coordinate-order label,
row mass 1 and column mass R^-4. The physical raw column
normalization is exp(W/2)/sqrt(R) times the normalized
counting contraction, exactly the original b=R.
ACTUAL-MOVING-DATA and the subsequent exact query, tilt
geometry and two-error notes give the analytic source-linked
Data values on a genuinely admitted original geometric good
event, while the complete typed actual path compilation
and strict Data receiver are not yet finished.

Most importantly the **uniform** h_i/hp marked bound in this
original MovingActual declaration is still an integrated
marked analytic source requirement (not a consequence of
finite m-positive integrability, positivity or this
definition check). Original ACTUAL-JOINT-TILT-LEDGER and
ACTUAL-POLYNOMIAL-TILT give its conditional analytic
derivation under the genuine all-depth original/corrected
marked Local and fixed-stop absolute source. The one-sea
finite coefficient now identified is the actual one needed
there. No claim is made that these remaining source
admissions or the global fitted parameter sequence have
been constructed. Physical gap not assumed.

## 4. Exact original receipts and pins

All original paths below are at 45ce40323324dbb3897467e97e394b13cbe824d3:

* mass_gap_u01_admitted_spectral_20261228/
  ActualU1AdmittedPolarityU01.lean ce151bafdee8f46d499d0b1c4b1650eee31f143a;
  ROOT_AUDIT.txt be12c643e6bc0151bdc32017a4c16447c3dceec8.
* mass_gap_u02_original_denominator_20261228/
  ActualU2GWAlgebra.lean f79ca736b5488f23eacd132b328e2e52cf3ff48b;
  ActualU2AdmittedSkew.lean f91f59c44c6fa04b7d7eb8a33fd18b2e7e0c205c;
  ROOT_AUDIT.txt 48fc991b49cd8470ae01716a9293c054153639f7.
* mass_gap_u02_finite_measure_20261228/
  MassInvertible.lean e18260533855f8ba3f089e6e819b50944f174cbb;
  OrderedReality.lean 3f943d3e44cb30998e58b03fe068a4a4f69305a2;
  SignedWeights.lean f77d19ef6d25680e58c798de61f77c392bed40fb;
  PartitionIndex.lean d7cf0ed0b24db68b2ebc6b87a21352799603c271;
  ROOT_AUDIT.txt e4c8b9e37cc061fbb822d644984bc19a81809fde.
  It records 115 fresh modules and 751 trust-zero reports with
  standard axioms only, including SignedWeights and PartitionIndex.
* overlap_adjoint_20261205/PositiveHistory/
  SeaRecursion.lean 202bee3be1806382fe778994c94cc6b4583f85cc;
  SeaNorm.lean 7468c70d38e07b5823bdd4fdaaf1e61630786e69;
  SeaCentered.lean 1c9907697befbfa8e41cda0a7ab02ccac9447e42;
  SeaHistory.lean 05dac2f1fcf5d6fed6b358bbbbcdce728c9dd29c;
  REVIEW.md 24b35e2b6c9c69fccc1a2ffe0069187536e30c5f.
* overlap_adjoint_20261205/MovingObserver/
  MovingTrace.lean aacf202bd74ec7df4dfafc9310f67e5d4eb3e78a;
  MovingActual.lean 34e00d3cd557e10f001b311df3b9c0927a1a66d4;
  FORMAL_REVIEW.md caa4815f9c2f85cc4936e294c09038d42499bcec;
  BOREL_REVIEW.md 3aaa65b8dbacea7caa12d1f45afcf848ed4bcace.
  BOREL_REVIEW reports isolated source check for 226 modules,
  1308 theorem reports; conditional finite receiver only.

These are inspected existing source/audit bytes; no new
4.19 rebuild is claimed. The new isolated 4.32 strict
receipts are independent scoped leaves only. The positive
sea/path/Data native chain and original integrated marked
actual source remain outstanding for the complete gate.
No U07/U1 score transition is claimed.
