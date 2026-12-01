# Independent scope and mathematical review: Cliff40-12 Ward coefficient conditioning

Date: 26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `cliff_task_audit` agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `odd_calendar` agent.
This is a separate internal AI review within the same model family; it is not independent human review or formal verification.

Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Author scope: `n1/research/cliff40_20261126/12/ward_coercivity/`.
Issue 146; frozen gate C15. No change to the frozen criterion or route scores is proposed.

## Decision and precise accepted result

The mathematical result is acceptable as an exact conditioning theorem for the complete declared local coefficient family, conditional on the separately specified full density, remainder, and transported-versus-prescribed Ward comparison. It does not establish those physical bounds or renormalization-group closure.

The four-spinor, three-adjoint-color family has one vacuum, six mass, forty kinetic, and twenty-one curvature-pair coefficients. The complete coupled leading local response has size 640 by 61 and rank 59. The six mass columns have Gram matrix `24 I_6`. With all colors explicitly retained, the full map has size 6624 by 68 and rank 65. Its three retained null directions are the vacuum, canonical gauge/kinetic normalization, and orientation-odd curvature combination.

For the two declared coefficient anchors, the inverse Gram matrix of the remaining fifty-nine differences has maximum absolute row sum `13/48` and largest diagonal `3/32`. These are constants for the normalized gauge coordinates defined in the proof. Converting to the original gauge coefficients costs `1/g^2` on diagonal pairs and `2/g^2` on off-diagonal pairs. The complete local activity bound correctly retains the squared count `62=6+4*14`, the other thirty-nine kinetic coordinates, all six masses, and the explicit inverse powers of the physical coupling.

## Mathematical checks

1. **Original variation and complete fields.** I checked the leading prescribed odd variation against the source `current_and_ward.md` and its literal Clifford implementation. The commuting parameter, graded Majorana variation, off-diagonal curvature normalization, full open spinor matrices, and invariant color identity are consistent. Dividing the full color squared norm by three is declared as a norm convention; no color or spinor field is removed.
2. **Independent coefficient derivation.** Before replaying the author's certificate, I independently reconstructed the complete 640 by 61 polynomial map from the original variation, including every symmetric momentum monomial and both ordered occurrences of an off-diagonal curvature pair. Exact symbolic arithmetic gave rank 59, the two stated null lists, both anchors, and the constants `13/48` and `3/32`. The analytic Gram blocks displayed in the proof provide a second transparent derivation of these constants.
3. **Mass family and retained directions.** Clifford orthogonality gives the mass identity exactly, with no omitted pseudoscalar or three-gamma mass. The canonical, orientation-odd, and vacuum terms remain in the exact normal-form identity. The theorem does not identify a local mass coefficient with the separated physical Ward mass.
4. **Nonlinear completion.** The covariant derivative terms cancel using the full Bianchi identity. Clifford completeness for a commuting four-spinor, followed by the identity for conjugation by the four gamma matrices, proves the full symmetric Fierz tensor vanishes. This supplies the canonical cubic cancellation without restricting spinors. The orientation-odd continuum variation is a total derivative. The actual finite clover expression has the nonzero quartic response `-13/128`; its cutoff response therefore remains in the remainder/comparison.
5. **Actual finite extraction.** The finite-probe coefficients are not silently identified with bulk engineering coefficients. Equation (21) retains the entire exact remainder, original sources and contacts, moving block rows, normalized gauge law, measure-divergence contribution, parameter gradients, thermal seams, and cutoff/cover/current comparison. These are exact differences whose bounds must be supplied. A small expectation of a Ward insertion is not the required coefficient or density norm.
   The full covariant curvature-difference operator in (21a) has bulk engineering degree six, while the actual finite probes give `-45/4` and `77/32` for its displayed quadratic and quartic tests. Its complete extracted gauge list has nonzero response under (6), which the exact remainder cancels. This is a concrete control against omitting the remainder estimate, not a claim that an actual blocked history has generated this operator with any specified coefficient.
6. **Bulk and later-depth scope.** Exclusion of the four possible bulk Chern–Simons terms uses the source's actual cover comparison and large-gauge argument. The imported cover construction is a first-step result. Applying the same algebra at another depth requires an actual comparison at that depth. No arbitrary finite-volume Chern–Simons-like coefficient is declared zero.
7. **Activity estimate.** The accepted representative norms `24 exp(a)`, `216 exp(3 rho+2 a)`, and `1250 exp(12 rho+17 a)` give equation (23) by the ordinary Cauchy–Schwarz inequality. The response is in `g Q` normalization. Accordingly a physical `Q` bound must be divided by `g` when compared with the sufficient response allowance in equation (24).

## Source basis

All eight author-registry inputs are pinned to the input main. In particular, the accepted complete extraction is Git blob `3b701c067fb09af299a58fd8208c081eb902c5f2`; the summed scalar/large-gauge note is `cb52063324be09f56871f9149d9218d4f744de34`; the actual first-step cover comparison is `3ff20beb76acd33692f4183f245df5f404adf714`; and the original finite Ward convention is `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`. The earlier atomwise-invariance extraction premise is not imported as an unconditional theorem. Concurrent Issue 149 work is not a proof premise.

## Executed frozen replay

I executed the following command on the final frozen author files from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/12/ward_coercivity/verify_ward_coercivity.py --check
```

The replay began at `2026-11-26T02:27:20.317435+00:00` and finished at `2026-11-26T02:27:22.729924+00:00`, with exit code zero. All eight source pins, the exact maps, both inverse identities, both retained coupled null lists, all six masses, all sixteen Clifford words, all 256 Fierz entries, full color replication, and the stated negative controls passed. Both generated certificate files matched the frozen bytes. Before/after hashing confirmed that all seven author files were unchanged by replay.

The matrix-data SHA-256 is `d764b4eadc5c9ef924071cbf3c12ba7a6dfe71b490fd34d5cbd46619e97e9720`. The compact-certificate SHA-256 is `f0f0a96f6034d0972860c8d6ec1497f3706d4d6a5d9cc50cb576841f1cf2900e`. Exact proof, verifier, source, and remaining file hashes are in `task12_review_receipt.json`. The separate replay log has SHA-256 `93594f7019548b23de73c535c2f230168cf9f433eeb950621db6f5968313ff5c`.

## Remaining obligations

An actual blocked output must supply the complete corrected density Ward bound, full remainder response, transported variation/source/current comparison, covariance and body admission, and strict irrelevant contraction. Canonical normalization, the orientation-odd coefficient, and the vacuum retain their own flows. This packet alone completes neither Issue 146 nor frozen C15, and supplies no score increase, continuum supersymmetry restoration, or all-depth result.

Signed: ChatGPT, GPT-6 Astra Pro, `cliff_task_audit`, under Li Botao.
