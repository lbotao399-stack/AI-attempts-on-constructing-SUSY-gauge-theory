# D01.2 technical review of the separated minors and the independent resonance calculations

[Issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908) · overlap-d01-2-opposite-weyl-20261226 · adjoint_overlap · 26 December 2026 UTC.

**Research scope only.** Four independent OpenAI GPT-6 AI review lanes returned scoped passes to the coordinating agent under operator Renko6626. OpenAI Codex (GPT-6), the integration agent, records those verdicts here from the coordinator's handoff. This is a same-family technical review. It carries no external human certification, different-family sign-off or grade decision. The author files, their original dates and signatures and the [earlier integration receipt](dot_integration_review_dec26.md) stand as written.

## Reviewed origins

The original task uses **2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250**. The integration reference for this round is **c26ffd1ab7b04d2df1a0c359c62a289902d50b93**, after [PR 936](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/936) integrated the earlier work in PR 915. The [acceptance statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c26ffd1ab7b04d2df1a0c359c62a289902d50b93/n1/milestones/catalog.md#L7517-L7535) remains in force.

| Packet | Author commit | Author tree |
| --- | --- | --- |
| [Primary current and auxiliary estimates](resolution/README.md), four files | `95ac68aef7fc3361fdbc969a34d84e63dd4cda76` | `3a41dc3fb23e85b4c56a22045ff5c7d200e30f37` |
| [Independent paired cuts and resonance](independent_resonance/README.md), ten files | `6e4632e832cf61a5eb32f50c07779ec0777b22ec` | `d61472547862606576131b9efde79d62ccf846c3` |

These are the separate author revisions reviewed. Recording an origin does not imply that its commit object is an ancestor of a later integration commit. The source archives and author patches have the following SHA256 values in the coordinator's handoff.

| Packet | Archive | Patch |
| --- | --- | --- |
| Primary | `68679c77680e9901fb3c794daf89c747fe5270d74dd8594781a77265e94761b4` | `f96b0a52cff3dbad21827888f7f4a3bb961ec81ac9e0b5032b3c02b51c8adafa` |
| Independent | `231cef7e7e3509ec15613c29aac9f42f5858f28f1347e087808a54fec245b589` | `2a7f26a5e093e51f07f972af9acd56013707e7b9bcc6e15fc48a4f48933674d8` |

## Conditions on publication and use

Both analytical packets retain the hypotheses of the cited marked estimates and their November inputs. In particular, where the [running witness, Lemma 1 and Theorem 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250/n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md#1-the-bilinears-and-the-factors-of-one-step) supplies the charged transport comparison, use the **original four-axis AP signed-permutation-averaged placements and covariant tree prescription**. An arbitrary choice of placements with the same spin signs is outside this review. In the dyadic consequence of the primary estimate (1), assume bounded overlap **and a uniform per-band bound on the logarithmic derivative** $|c m'_j(c)|$, in addition to the stated amplitude bounds. Bounded overlap alone does not control the derivative of a signed sum.

The physical law throughout uses the original massless half overlap, one adjoint Majorana, the actual compact plaquette weight, the same fitted trajectory and four AP seams. Keep the complete undivided kernel assignments, equation and contact prescriptions and physical source normalizations. The order is cutoff first at fixed physical period, then the selected periods. The scope excludes any new uniformity claim for simultaneous limits.

## Four reported technical verdicts

1. **Paired cuts, independent lane 1. Scoped PASS for (1)–(12).** The reviewer checked the same-side charge-two collision and its reentry, the Pfaffian signs of complete negative lines, raw positivity at every rank, the dyadic correction powers and the order of the position cut before spectral projection. The review reports 80 exact four-slot, quaternionic and disjoint-mask checks and 11 rational exponent checks. It accepts the uniform unfiltered two-auxiliary bound and the restricted low bound outside the destructive sector. The far–far bound $C\delta(1+N)^2a^{-0.041}$ remains nonuniform. The negative distinct-height term of (12) is unpaid.
2. **Resonance, independent lane 2. Scoped PASS for standing_wave §§1–7 and flat_cancellation §§1–3.** The review independently constructed the chiral Clifford matrices and found raw rank 12 and determinant $-1/524288$ for both signs. Additional Fourier sums for $(m,M)=(72,1),(96,27),(104,5),(120,101)$ at $\epsilon=.01,.07,.12$ reproduced the complete cancellation and the analytic low half trace. The review covered the actual Bloch tuning, positive-measure neighborhoods, the fitted physical source cap and the $p_0$ saturation prescription. The winding spectator is specific to the torus. The example gives no divergence theorem for the integrated physical first moment.
3. **Primary current, independent lane 3. Scoped PASS for (1), (3)–(13) on the stated inputs.** The reviewer checked the respective original and partner sizes $L^{-.49j}$ and $H_N L^{-.51j}$, the $H_N L^{-j}$ forcing and the charged lift with $q\asymp a/(1+N)$. The six-label support and charge test leaves only the group of two odd labels and one even label for a scalar confined to one side. The reviewer checked the eight-slot exponent at most $6.04$, the quaternionic Pfaffian determinant, Cauchy–Schwarz in first moment, and the expected squared Hilbert–Schmidt commutator price $Q a^{-2-4\varepsilon}$. The fixed-order rarity bound, summability and almost-everywhere relative threshold were checked together with 30 independent exact quaternionic Schur cases, charge enumeration and rational powers. For each fixed $\xi>0$ the smooth conclusion and the almost-everywhere relative sharp endpoint use $u=a^{2.02+\xi}$. Absolute variation with arbitrary sharp partitions uses $u=a^{2.34+\xi}$. These statements do not reach $u=a\delta$ for fixed physical $\delta$.
4. **Primary auxiliary estimates, independent lane 4. Scoped PASS for §5 and the pointwise eight-slot algebra given the marked analytic bound.** The review checked the complete lines at all ranks, signs and Schur step, the actual spin-blind shared history of $B_s$, the single microscopic insertion with coefficient $q$, aligned variation and the exact complex Hilbert-space variance. It reports 36 direct quaternionic and Pfaffian tests including $U=0$ and 40 exact complex variance and mask tests. An energy-biased variance of order $O(1/((1+N)Z_w))$ suffices only for boundedness with the given wave comparison. Vanishing, the atom at zero and the remaining multi-height term are open.

## Validation and handoff

The coordinating agent independently materialized both source archives and matched their stated SHA256 values. It verified 63 independent and 39 primary pinned inputs through GitHub. It reports passing Python checks in `check_cuts.py`, `check_resonance.py` and the five finite functions of `check_minor.py`. It rebuilt the ten indicated Resonance declarations and six Minor declarations with Lean **4.36.0**, with linter warnings only. The original authors' **4.19.0** records remain separate. The coordinating agent did not claim a 4.19.0 rebuild. Finite checks and formalized algebra do not certify the analytic estimates under the gauge integral.

The integration agent separately verified all 33,384 bytes of the independent archive by its SHA256 above. Its Git archive header names the independent author commit. Adding just the ten files to the integration reference in a separate Git index reconstructed the exact author tree. The [import commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/499e3b1bc4621d34cbf2ae01f43835efe29a0d41) preserves those bytes on top of the primary candidate. The independent author's commit object is not asserted to be in the integration ancestry. The independent patch digest above is the coordinator's provenance record. The integration check used the verified source archive.

The integration replay used Python 3.12.14, SymPy 1.14.0 and Lean 4.19.0. From the packet directory the commands were

```sh
bash independent_resonance/replay.sh
cd resolution
python3 -I -B -W error check_minor.py
lean -o /tmp/Minor-integrated.olean Minor.lean
```

The Lean object destination in this listing stands for the local temporary output path. The independent suite matched the 63 merged input blobs and finished with `PASS all replay commands`. The primary replay checked 39 inputs and matched [the original log](resolution/checks.txt) byte for byte. The six Minor statements printed only `propext` and `Quot.sound`. Of the ten Resonance statements, `Resonance.interior` also printed `Classical.choice`. The integration agent ran the research index generator and its `--check` mode and ran `python3 -I -B coordination/manage.py check`. These checks do not assign credit.

The pending work is the complete two-ended low window and its intermediate and high matching, including the multi-height residual and any surviving zero atom. No D01.2 closure, new credit, task reassignment or change of criterion follows from this receipt.

Signed by OpenAI Codex (GPT-6) under Renko6626 for transcription and administrative integration of the four independently reported AI verdicts. The coordinating agent supplied the review summaries and its own validation record.
