# Scope and open estimates

[Results](README.md) · [Replay](replay.md) · [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)

## Model and provenance

The input is the actual finite $SU(2)$ adjoint half-overlap
regulator with periodic gauge links, four antiperiodic fermion
seams, equal sides, the smooth gauge collar, the existing real
gauge parameter and one oriented Majorana Pfaffian. The
[finite definitions](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean),
[measure](../mass_gap_u02_finite_measure_20261228/README.md)
and [occupied algebra](../mass_gap_u02_occupied_20261228/README.md)
are taken from [the pinned tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1a226944e8b074811350af4694e75e5d7d5790e5).
The [manifest](inputs.json) lists the exact imported files.
The new proof does not change the definition of `masslessTuning`.
It considers the family of existing massive matrices at the
same links and gauge parameter. Physical source scaling uses
$0\le m\le1$.

## Which written statements are supplied

| Source argument | Result here |
|---|---|
| [Source §1](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) | The polynomial complete-line insertion and the degree rescaling for arbitrary ordered centered inputs, using the original charge and order. The independent raw unit and incident terms are outside this centered formula. |
| [Source §3, (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) | Pointwise norm chain, mixed bound and integrated splitting, also for arbitrary bounded measurable line choices on a common history. Singular massless vacuum and vanishing rows are allowed. |
| [Source §3, (6)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and [Local (7)](../overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md) | Empty-first sector estimate in one paired coordinate, after specifying its row and the remaining output list. Transport of an arbitrary direction to such a frame with its norm factor is left to the application. |
| [Positive sea and sharp lines](../overlap_adjoint_20261205/PositiveHistory/README.md) | The proof here supplies an undivided, positive envelope on a full retained exterior coefficient. It has no sharp frequency mask. It leaves the spectral estimates in that calculation separate. |

In particular the mixed estimate sums over a fixed list of
single slots and all output occupations. If an application
uses a linear combination of several input lists, their
coefficients and summation cost must also be accounted for.
A joint flag may depend on the auxiliary choices. Projection
to product Haar is required for the original normalization.
A link-dependent test on a history with a different marginal
would require its own change-of-measure proof.

## What remains

For U1.U04 the next task is to bind the trajectory's actual
propagated row lists, auxiliary kernels and retained stencils
to the measurable data in [Events](events.md). One still
needs an interacting estimate on the positive readings with
the actual rough and exceptional-scale flags. The inequalities
on each event do not make the right side small. Even the
total positive reading can grow with the output list. The
power in [the finite mass comparison](response.md) depends
on the size of the microscopic lattice and cannot control a
physical limit on its own.

For U1.U08 and U09 the remaining estimates involve the actual
sharp source terms, their comparison errors and the selected
limits. The whole-vector bound alone supplies no estimate on
the absolute value of each separate spectral assignment. It
also gives no kinetic lower bound on the fine kernel of the
uncut observer in U1.U07.

The intended positive-sea application takes $m=a\rho$ with
$\rho\to0$ on a common prescription, at fixed physical period
first, then increasing period. The finite formulas are valid
at each such stage. This packet supplies no new choice of the
trajectory, limiting field or supersymmetric sector. It does
not prove the [unconditional Xu gap](../mass_gap_formal_20261227/COMPLETION.md).
No milestone or diagnostic grade is requested from these
finite statements alone.
