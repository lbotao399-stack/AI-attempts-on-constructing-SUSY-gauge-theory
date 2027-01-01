# Strict magnetic positivity at finite cutoff

For every `N : ℕ+`, every `c` satisfying `Paper.IsCutoff c` and **every real bare coupling**,
\[
                         Z_P(N,c,\beta)>0.
\]
Here $Z_P$ is the actual mass-normalized `partitionP` with periodic gluino and one unit of magnetic flux, at zero bare gluino mass. The proof supplies a field in the support of the original gauge measure where the periodic overlap has full rank. It uses neither a renormalization trajectory nor an input magnetic vacuum value.

The [joint entry](CheckMagnetic.lean) imports the results below. They are proved in Lean 4.32.0 in the namespace `TargetMagneticSupport`.

| Question | Result |
|---|---|
| Which fields can have a zero mode if the adjoint hops commute? | [`energy` and `fixed`](TargetMagneticSupport/Energy.lean), [`constant`](TargetMagneticSupport/Flat.lean) |
| Can a periodic fermion see a twist even when all signed plaquettes are one? | [`corner`](TargetMagneticSupport/Seam.lean), [`blocked`](TargetMagneticSupport/Block.lean), [`full_rank`](TargetMagneticSupport/Witness.lean) |
| Does a single witness give a strictly positive integral? | [`ratio_pos`](TargetMagneticSupport/Mass.lean), [`support_pos`](TargetMagneticSupport/Open.lean), [`origin`, `strict`, `unnormalised`](TargetMagneticSupport/Strict.lean) |
| Is there a zero-free domain in the complex bare coupling? | [`strip_ne`](TargetMagneticSupport/Strict.lean) removes the real-point premise in [#2876](../target_vacuum_continuation_20270101/TargetVacuumContinuation/Strip.lean). |
| How much does changing a real comparison point cost? | [`change_cost`](TargetMagneticSupport/Ratio.lean), [`anchor`, `interval`](TargetMagneticSupport/Anchor.lean) |
| What remains on the original schedules? | [`fp` and `relative`](TargetMagneticSupport/Schedule.lean) apply to every schedule. [`floor_of_prices`](TargetMagneticSupport/Floor.lean) gives a sufficient criterion for the full `floor` clause. |

## Boundary of the result

The strict sign holds at each finite lattice size, including $N=1$. The neighborhood and the positive lower bound on bounded coupling intervals may depend on $N$ and $c$. The complex strip narrows with the fine volume. To obtain the uniform lower bound in [the original energy statements](../target_reconstruction_20261230/TargetReconstruction/Statements/EnergyFamily.lean), the last theorem still requires an antiperiodic reading, an upper bound on the relative free energy and control of the change of coupling, all at the indicated scales. In particular it makes no positive assertion about the cutoff limit of the magnetic reading. Neither `OneInputs` nor the interacting field theory is constructed here.

[Mathematical proof](PROOF.md) · [Build and replay](RECEIPT.md) · [Declaration inventory](declarations.tsv)

Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. [Claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8280284919) under #1639 for the adjoint construction #305. This submission makes no scoring change.
