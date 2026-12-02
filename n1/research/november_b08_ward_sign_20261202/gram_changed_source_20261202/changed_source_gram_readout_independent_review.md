# Independent review of the complete residual Gram and original Ward readout

Task `cliff40-16`, Issue 150, PR292. Human operator: 李博滔. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/rg_supplier`. Author: `/root/acceptance_audit`; the logarithmic-ray interpolation and the reader-weighted sufficient criterion were contributed by `/root`. This is a distinct internal AI review, not an external referee report or a Lean certification.

**Verdict: accepted in its two expressly separated scopes.** Sections 2–5 prove a complete finite-transfer limitation of the proposed Gram-to-sign inference. Section 6 proves an exact sufficient inequality on the original marked transfer space. The finite transfer is not identified with the interacting Wilson theory. The actual weighted complete-residual bound and the required physical slope inequality remain unproved; no negative physical Ward sign or score credit follows from this packet.

## 1. Final frozen bytes

The review binds the corrected final proof, including the explicitly real nonnegative tolerance before (25) and the definitions of the inherited Wronskian and derivative-current reading before use. I rehashed the exact final files after these corrections.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| [Proof](residual_gram_ward_orientation.md) | 24203 | `196e0bdb53474ee1398dc2d31a853cb6ba247496eaa8f939a75c3cbbb2bb8009` |
| [Verifier](verify_residual_gram_ward_orientation.py) | 19776 | `f9bb2edd59c8898211c396ac52792409a5b9f60ea768c52f0cf5bf0cac6362d1` |
| [Immutable sources](residual_gram_ward_sources.json) | 11454 | `4db704157f85fbec7c7368deac76c99d6826774f76cdce254163087c1a286580` |
| [Author receipt](residual_gram_ward_receipt.json) | 10022 | `21c112c4f370ba1c073e9ecbf4aa39555b009f6d3c987913da67d53ebe5dbba6` |
| [Artifact manifest](residual_gram_ward_manifest.json) | 1093 | `817ad1359b6e84d1016e3c27ebdbe1e2b4e8522415615daa49853ec6942c2522` |

The correction changed only the proof and its artifact-manifest binding; the verifier, immutable-source manifest and executed receipt are unchanged. No author artifact or earlier packet was edited by this reviewer. Concurrent PR292 additions are outside the patch made by this review and must remain present in publication.

## 2. Independent source retrieval and integrity

I independently fetched all nine files from the exact repositories, commits and paths in the source manifest. For each returned file, I reconstructed the immutable complete byte sequence, checked the Git blob SHA-1 with the `blob <length>\0` header, checked SHA-256 and byte length against the manifest, and compared the result with the source cache. All nine checks passed. The manifest contains the full paths, immutable links, SHA-256 values and declaration locations; its own SHA-256 is bound above.

| Exact source | Commit | Independently verified Git blob SHA-1 |
|---|---|---|
| Full-spinor endpoint margin | `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | `88d0782b3db2da1ed29b6cb37e6256500cdd0dcc` |
| Complete longitudinal spectral covariance | same commit | `1fed9ac2c35b89221e3c11180cb2f1310bb707f6` |
| Complete physical source-transfer theorem | same commit | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` |
| Logarithmic-ray orientation obstruction | `30ef9cafee079b2ccc0cee05feab63dc65b0faeb` | `115e3b38241d5a809d82b5552e2478d9fe8c377c` |
| Native heavy-spin residual | `2c176c5f0366f673052eabea30a6cc0397d39f59` | `077fc4d3bf04a1b9ab7bdcd376d2a9c358a4ad36` |
| Same-density Gaussian source obstruction | same commit | `84c8dec1894e5f23b62966f5cb748b2b6e257329` |
| Published negative-mass source plane | `050f5b88d1eb30f87de9e3dfc267c3a875352836` | `2a8f3caa952f006a14ecb0e413dc485b4f856846` |
| Its original-frame verifier | same commit | `8d97717cc2ecf82f8ecc222b25b7574faa74967f` |
| Primary November `Calibration.lean` | `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | `8302b0a7d1e41c3c48877bc86c54815501490b69` |

The November source is used only for its original marked/unmarked same-run density requirement. It supplies no Wilson–Majorana sign theorem or identification of the finite example. The transfer donor retains the original antiperiodic ordinary trace, temporal holonomy, exact coincident source map and physical gauge-invariant Hilbert space; a periodic supertrace is not substituted.

## 3. Native spinor, thermal orientation and complete history checks

The example uses every state of its declared two-mode Fock space and every original four-spinor output. The two rational spinors and their coherent images form a complete orthonormal four-spinor frame in the pinned original Clifford convention. All four components of every frame vector are nonzero. The marked operators are odd, satisfy the exact coherent adjunction rule and obey the displayed spatial inversion law. This is a newly declared finite operator model; it is not obtained by deleting states or spinor components from the physical Wilson integral.

I checked the sign of the centered marked derivative from the ordered thermal trace. Its multiplier on the even-to-odd entries in (4) is `+3/4`, with the opposite sign on the coherent reverses. Multiplication by `gamma_0` and the centered derivative each reverse the coherent adjunction sign. Keeping this convention is essential: merely assigning a positive spectral gap without the original coherent order would not determine the required Ward orientation.

Both thermal terms in (8) are present, with the exact powers inherited from (7). The canonical partition is the ordinary trace over all four states. The numerator is the product of two separately summed original readings. The independent replay explicitly sums all `16 times 16` ordered state-pair products per fixture; it does not restrict the determinant to a shared transition or a single history.

The electric, magnetic, temporal-supercurrent and temporal-electric marks are formed before taking the original readers. Equations (10)–(12) then follow directly, including the signs of both determinants and the factor `9/8` in the numerator. At each fixed admitted period the numerator is negative for `beta>N`; on the prescribed logarithmic ray it is positive. The all-period inequality `4 log N<N` is proved by the displayed initial rational exponential certificate and a strict three-step increment. It is not inferred from a finite list of periods.

## 4. Complete complex Gram calculations and the strengthened example

For the two-current family, minimizing the complete source square over its electric coefficient gives the exact residual norm `3/(N+beta)`, with the equality combination recorded in the proof. The mixed electric/magnetic term is retained in the Gram. The verifier checks the exact symmetric matrix inequality, which also proves the claim for arbitrary complex coefficients because the matrices are real Hermitian.

For four independent reader coefficients, the two orientations can be cancelled separately in the electric/source combination. Their remaining weight ratio is exactly `2^(N/3)`, giving the factor `2^(N/6)` in the first four-reader norm. This is a consequence of the two retained arcs, not a missing orientation.

The additional magnetic pair (15) is a full coherent pair on the same four states. It gives an extra magnetic residual as well as an extra source contribution. Both are included in the exact constant (16). Cancelling the first-pair source in the two orientations leaves the source denominator `2^(-N/3)+2^(-2N)` relative to the larger arc. The residual numerator is exactly `(9/4)[1+(2N/(N+beta))^2]2^(-2N)`. The displayed equality vector attains the larger of the two orientation ratios. Thus (16) is the optimal complete four-reader bound, including the new magnetic residual.

The added pair changes the complete norm and Wronskian, while its contribution cancels from the two original determinant combinations. I independently checked these cancellations algebraically. The strict Wronskian in (17), the positive reflected norms, and the common determinant zero at `beta=N` are compatible. The common zero is not advertised as an admissible physical critical mass.

The complete short Gram in (18) has two equal blocks, with the stated determinant and trace. The lower eigenvalue estimate, both inverse-form comparisons and the physical-unit floor (19) follow with the exact constants shown. The physical floor exceeds the published numerical floor for `beta>=1`, while the complete upper, inverse and transfer-energy budgets also fit. This checks a limitation of those numerical premises. It does not assert that the example satisfies Wilson gauge convolution, local plaquette estimates, the microscopic density map or the remaining physical Ward identities.

## 5. Independent derivation of the original weighted criterion

I independently derived Section 6 from the full marked Hilbert–Schmidt form and the original readers. The centered derivative is selfadjoint as the real ordered-pair multiplier (20), commutes with the full output `gamma_0`, and requires no bounded inverse of the physical transfer. Equation (21) expresses its squared norm through the three unshortened current traces at `t`, `t-2` and `t+2`. Their remaining arc exponents are at least eight on the stated domain; the original marked Hilbert–Schmidt bounds therefore put the complete current in this domain.

At `m=-1/2`, the hopping parameter is `1/7`, within the source-transfer theorem's interval `(0,1/6)`. This uses its finite exact transfer algebra, without extending a small-mass asymptotic estimate. `/root/ward_mass` separately reviewed this native-domain matching, derivative orientation and complete heavy coefficient and reported agreement; the algebraic verification here is independent of that report.

Solving the complete heavy identity for the electric column leaves the factor `3/2` in (23). The remaining current term cancels as the exact scalar sum `G_+(partial_0^c c_1)+(partial_0^c c_1)(-G_+)=0`. This is cancellation of complete integrated readers. It does not couple or identify the independent histories in the determinant.

When `G_+>|partial_0^c c_1|`, the displayed full reader weight is positive, its current square is the original `W`, and its current/derivative pairing is the negative of `G_+^2-(partial_0^c c_1)^2`. Weighted Cauchy gives the derivative-square lower bound used in the proof. For the explicitly stated real `epsilon>=0`, the second inequality in (25) puts that lower endpoint in the decreasing region of the upper quadratic expression in the derivative norm. Substitution gives exactly (26), including its factor `2/3` and strict sign. The nonnegative tolerance qualification is necessary and is present in the final bound reviewed here.

The full positive square root (27) is a linear combination of the two original readers. Consequently a valid estimate for the entire independently readout-transformed source family can supply its current side. The changed heavy residual is still a different complete ordered source. Neither a source Gram floor nor the unweighted residual constant alone supplies the actual slope condition and signed scale in (25). The positive-numerator examples therefore do not contradict the weighted criterion.

## 6. Executed checks and evidence limits

I inspected the implementation and independently ran the author command without replacing its frozen receipt:

```sh
python3 -I -B verify_residual_gram_ward_orientation.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache
```

The command exited zero with **PASS4272**, 60 complete finite fixtures, 15,360 independently ordered history pairs and all nine immutable sources. It includes the full original matrices, all four spinor outputs and states, derivative and coherent signs, all three source families, exact two- and four-reader Gram inequalities and equality vectors, both inverse forms, neighboring-time derivative domain, strict-Wronskian crossover, and nonvacuous cases satisfying the signed bound (26). This is an independent execution of the author's checker, not a second proof of the physical input inequalities.

Before this replay, I independently implemented a separate exact SymPy calculation with the full original matrices and both arcs. It passed **150 assertions over 12 complete trace cases**, with admitted periods 36, 48 and 96, two couplings on opposite sides of the crossover, and both electric amplitude conventions. It checked the coherent adjoints, the weighted identity, its two scalar pairings, the weighted Cauchy lower bound and failure of the sufficient threshold in positive-numerator cases. That calculation tested the reader criterion directly and was not an execution of the author's checker. The subsequently added magnetic pair was reviewed by the analytic cancellation and optimal-ratio calculations in Section 4 and by the complete author-checker replay above.

The arbitrary-period assertions are algebraic proofs in the note, not statistical or floating-point extrapolations. The remaining physical obligation is precisely the actual complete heavy-source comparison in the positive original reader weight, together with its slope and scalar threshold, or another route satisfying the unchanged full criterion. All original Wilson sources, density terms, transported curvature, cubic terms and required contacts must remain in that comparison. This packet does not discharge it or justify a score change.

**Review signature:** `/root/rg_supplier`, OpenAI ChatGPT, GPT-6 Astra Pro. Accepted against the five final artifact hashes in Section 1, with the two scopes and the unproved physical premises stated above.
