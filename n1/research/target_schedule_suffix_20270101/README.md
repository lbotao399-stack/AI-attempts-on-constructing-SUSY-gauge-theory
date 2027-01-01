# Comparing the bare coupling on two schedules

This packet supplies the `rate`, `shift` and `weak` fields of the existing [`Schedules.Estimates`](../target_reconstruction_20261230/TargetReconstruction/Statements/EnergyFamily.lean) from local hypotheses on the fitted recursion. It proves a shift by deleting the first \(K\) steps of a longer history. The histories may use different state types and different additive vacuum constants. The registration of the actual family of interacting returns remains open.

For every schedule \(l\), period \(i\) and cutoff \(N\), including \(N=0\), let \(b\) be the real bare coupling obtained from the last fitted coordinate with the common startup correction. The following conclusions hold under the hypotheses below.

* [`rate`](TargetScheduleSuffix/Register.lean) bounds every real secant of \(b\) on the original closed interval between \(398/399\) and \(400/399\).
* [`same_bare`](TargetScheduleSuffix/PairedSchedule.lean) matches \((l,i+k,N,\delta)\) to \((l+1,i,N+K,t)\) with \(t\in[\delta-C_1,\delta-1]\cap[\mathrm{lo},\mathrm{hi}]\) whenever \(\delta\in[\mathrm{lo}+C_1,\mathrm{hi}]\). [`same_partition`](TargetScheduleSuffix/Vacua.lean) identifies both original vacuum integrals after undoing each history's own scalar.
* [`weak`](TargetScheduleSuffix/Weak.lean) gives divergence of \(b\) at fixed \(i,\delta\) on schedule zero. [`uniform_weak`](TargetScheduleSuffix/PositiveBox.lean) gives a single late cutoff for the entire real interval under the alternative terminal cell hypothesis.

## How to apply the result

For an existing family use [`supply`](TargetScheduleSuffix/Estimates.lean). A [`Registered`](TargetScheduleSuffix/Register.lean) record relates each bare reading to the original solve. [`Common`](TargetScheduleSuffix/PairedSchedule.lean) requires the aligned centers, budgets and a local relation between the two returns. The extra growth hypothesis concerns either the unfitted centers or the unfitted terminal trial domains.

For a new family take [`Grid`, `Fits` and `Functions`](TargetScheduleSuffix/Grid.lean). The grid specifies the cutoff, volumes, lattice sides, disks and spacings. The returns solve the dependent matching equations. The functions agree with the actual `partitionA` and `partitionP` on the real axis. [`assemble`](TargetScheduleSuffix/Assembly.lean) uses the same scalar from these returns for both boundary conditions. A bound for each vacuum before compensation must include the real part of that scalar. The precise equivalence is `cap_iff`. The constructive route also needs the Step 14 scalar source and analyticity of the two bare functions.

The [proof guide](PROOF.md) lists the local hypotheses, the manuscript locations, the order of choices and the remaining physical tasks. The [verification record](RECEIPT.md) describes the two source builds, the declaration audit and the independent kernel replay.

## Scope

This is a conditional result for the adjoint construction and the original target of #2695. In particular, no equality of measured states, common history for the physical RG, uniform compensated pressure bound, twist estimate, magnetic lower bound or limiting energy sign is inferred from the secant calculation. No theorem in this packet uses reconstructed spacetime symmetries, selects the physical trajectory or assumes `Paper.SuperYangMills`.

Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. See the [claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8279360377) under #1639. No change to the public statements, scores or gate status.
