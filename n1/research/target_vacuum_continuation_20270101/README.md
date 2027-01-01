# Entire finite vacuum integrals for the two boundary conditions

For every positive lattice size and every real cutoff function satisfying `Paper.IsCutoff`, the two vacuum integrals on the target lattice admit entire continuations in the **bare coupling**. The result includes the periodic gluino with one unit of magnetic flux. It uses a common mass orientation, the actual doubled links and the real compact gauge integration domain. It requires no choice of renormalization trajectory.

To apply this to the **schedule parameter**, the input [`Continuations`](TargetVacuumContinuation/Compose.lean) asks for `b_hol`, a holomorphic scalar `u` and the agreement `u_eq` on the real interval. There are no new vacuum functions to guess. [`size_iff`](TargetVacuumContinuation/Size.lean) proves that for the resulting schedules the exact `size` clause of #2695 reduces to one estimate `UniformCap` for both sectors and all schedules. [`necessary`](TargetVacuumContinuation/Agreement.lean) proves that choosing different extensions cannot evade this estimate.

| Result | Lean entry |
|---|---|
| Both entire functions and their values at every real coupling | [`analytic`, `original`, `anti`, `flux`](TargetVacuumContinuation/Continuation.lean) |
| Support bound for the half-traces | [`active`](TargetVacuumContinuation/Trace.lean), [`active_all`](TargetVacuumContinuation/Width.lean) |
| All orders of the centered derivatives on each vertical line | [`reduced_le`](TargetVacuumContinuation/Recentering.lean) |
| Nonvanishing at finite size, with the positive real point explicit for P | [`anti_strip`, `magnetic_strip`](TargetVacuumContinuation/Strip.lean) |
| Agreement on the real schedule, uniqueness on the complex disk | [`reading`](TargetVacuumContinuation/Compose.lean), [`fixed_values`](TargetVacuumContinuation/Agreement.lean) |
| Transfer of the other estimates and the original order of quantifiers in `OneInputs` | [`estimates`](TargetVacuumContinuation/Estimates.lean), [`same_arrays`, `install`](TargetVacuumContinuation/One.lean) |

The [proof](PROOF.md) relates these statements to the original [schedules](../target_reconstruction_20261230/TargetReconstruction/Statements/EnergyFamily.lean), with the same lattice for both boundary conditions. The [verification record](RECEIPT.md) gives the exact inputs and the replay commands.

## Scope

The complex disk of the compensated schedule and the bare-coupling strip play different roles. The strip gets narrower with the number of fine plaquettes. It supplies neither the required volume estimate on the disk nor a lower bound uniform in the cutoff. The interacting estimates, physical registration, limiting sign and construction of the common array remain open inputs here. This packet does not establish unconditional existence or change any score.

Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. [Claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8279728885) and [scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8279867433) under #1639, native adjoint construction #305.
