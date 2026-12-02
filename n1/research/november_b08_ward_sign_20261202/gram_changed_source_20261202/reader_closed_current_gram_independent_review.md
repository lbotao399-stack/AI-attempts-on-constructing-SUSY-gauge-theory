# Independent review of the complete four-reader current Gram

Task `cliff40-16`, Issue 150, PR292. Human operator: 李博滔. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/rg_supplier`; author: `/root/ward_mass`; extension proposed by `/root`. This is a distinct internal AI mathematical and source review. It is not an external referee report or a Lean certification.

**Verdict: accepted within the stated scope.** The complete electric and magnetic currents can be combined with their independent original `gamma_0` readouts, with the same stated short-time, inverse-form, physical Gram and propagated positive-form constants. Every source column remains the original complete canonical operator. The result does not estimate the extra differentiated-density, cubic or transported-curvature residual relative to the original current, and does not prove the negative Ward numerator or change the score.

## 1. Exact reviewed artifacts

The following bytes were independently read and hashed after the author froze them. No author artifact was changed during this review.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| [Proof](reader_closed_current_gram.md) | 21561 | `15341ef2337a9ee6c63bb5fd2454e671ff6b795e7be9beed009d56357a7df6ea` |
| [Verifier](verify_reader_closed_current_gram.py) | 24078 | `e333a977769a37cbdc104eb8f73270561adebd74778e394e4edbf3e42c4c7515` |
| [Source manifest](reader_closed_current_sources.json) | 6415 | `0fb97ed57956502ff0a8986cd481e1f1c45974e14f997d7114bdf06ed5fceab1` |
| [Author receipt](reader_closed_current_receipt.json) | 1290 | `61694f22469b7730c1f6b389a9e91e73a25e39f221c30d6da384fe1167c7cbf8` |

The input PR292 pin is `2c176c5f0366f673052eabea30a6cc0397d39f59`. The manifest separately records the instruction pin and each immutable mathematical donor. Concurrent additions at PR292 head `1c655dd33e706636ba69a33f079fec8a8835dadf` are not used as unstated premises. Publication must retain those additions and the frozen prior packets; this review adds only the present file.

## 2. Independent immutable-source audit

I independently obtained the seven source files at the manifest's exact repository, commit and path. For each file I checked its byte count, SHA-256 and Git blob SHA-1, including the Git `blob <length>\0` header. All seven agree with the manifest. The full repository paths and immutable links remain in that hash-bound manifest.

| Donor | Git blob SHA-1 | SHA-256 |
|---|---|---|
| Published complete source-plane theorem, `050f5b88d1eb30f87de9e3dfc267c3a875352836` | `2a8f3caa952f006a14ecb0e413dc485b4f856846` | `73bd160ff6cbde07ca7561f9e8b87f20bdcd1562a4aa72e9f2838c39b721cb78` |
| Complete short-time lower bound, `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce` | `4512df67272327851a26cf643faaedea4158a4e0` | `31c10f08c89bc44994d7b432a8258701414461ebb832a3abc5acd49afec59153` |
| Local Haar current transport, same commit | `820f674de16035775130b823a60c11758a490cfb` | `50105e8004662e81ce08fc589672b4caa4a6a631265adea99ba327c8f105c490` |
| Complete adjoint bilinear and score, same commit | `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7` | `9f023ec3fdf721876e3634f00f7443f1390bb7ff453d1df3f03530e75fce6b81` |
| Actual Wilson density-mark transport, input PR292 | `748db1fcbefeb34634bb71583590514ca73637b7` | `bbf130fa99c2a2c128fc8cc0ef165fd2d8e404da06d18646d88635a1280677a2` |
| Physical-current discrete Wronskian, `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | `fea56c07aefea11f69174a4652f3d9c40f340e37` | `6c87231700ab05dd655cc0944e5f5fae25eef3c21ec7c5818f85927b10db2528` |
| Primary November `Calibration.lean`, `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | `8302b0a7d1e41c3c48877bc86c54815501490b69` | `847cf32f30bbff346e5a2209d9ec85651006b9247ced9f709e3795ffce2364d7` |

The November declarations specify the actual marked/unmarked same-run density requirement. Their inclusion is a source-preservation requirement, not evidence that the required calibration law has been proved for the Wilson–Majorana theory.

## 3. Complete-source proof checks

The admitted domain remains `3 | N`, `N >= 36`, `t=N/3`, `-3/4 <= m <= 1/2592`, `beta >= 1`. The four complex coefficients in proof equation (2) may depend on the external parameters; they do not depend on the integrated gauge fields or histories.

The new lower-bound step is valid for the **full** filled-state test vectors. In the original frame, the exact complete coherent adjoint rows acting on the filled vector have the form `(epsilon c F |full>, F c^dagger |full>)`; the lower block is zero because `c^dagger |full>=0`. The derivative row obeys the same identity with the complete `F'`. The original electric and magnetic Clifford factors are block diagonal, whereas `gamma_0` interchanges the two output blocks. Thus the complete original and readout-transformed test vectors are orthogonal. This applies to their nonzero one-, three- and five-hole terms, including the full second Cauchy test. It is an identity of these chosen test vectors; no physical source row, Fock state, contact or history is removed.

The old two-current Haar cancellation is retained within each of the two output-block copies. The four-test lower overlap and the unchanged first and second inverse-test bounds therefore give the displayed lower constant. The complete source operator upper bounds require the additional factor two, which is paid explicitly: the prior `192 N^3` and `154 N^3` exponents leave room inside the retained `200 N^3` budget. The double Cauchy lower bound with its explicit `2^(-124) N^(-18)` prefactor is covered by the stated `2400 N^3` exponent on the admitted domain.

The separate complex adjoint is also checked. The coherent matrix `-C gamma_0` is unitary and anticommutes with `gamma_0`; adjunction therefore conjugates the first two coefficients and conjugates **and negates** the last two. This preserves the full coefficient norm and justifies both inverse forms without asserting an adjoint symmetry for a fixed arbitrary complex source. Proper spatial spin rotations commute with `gamma_0`, so the translation and cubic averaging required by the imported per-link bounds survives for every source in the stated family.

The original denominator is `Z_N=Tr_phys T^N`. The full two thermal arcs and their original lengths are retained. The finite physical Gram floor follows by the same positive spectral interpolation and partition bound as the published two-current theorem. It is not a conversion from an unsigned or regular-reference law. Its strong cutoff dependence is explicitly retained.

The four-by-four Gram is exactly the displayed block matrix with `G` and `H`; all electric/magnetic interference and both reader placements remain. Hermiticity of `H` follows from the original self-adjoint output `gamma_0`, which commutes with the physical thermal and polar factors. The lower bounds for `G+H`, `G-H`, and `c_2-|c_1|` follow by substituting scalar coefficient vectors in this complete matrix. No modification of the original readout or physical state space is involved.

## 4. Positive forms, original denominator and limits of use

The per-link logarithmic form, positive score, full fundamental squared error, adjoint absolute and absolute-adjoint errors, and potential-cut plaquette estimates retain their original cuts and auxiliary norm factors. In particular, equation (19a) has the required `beta` inside its square root. A first logarithmic moment is not converted into a squared adjoint-error estimate. The potential multiplier is used in its original potential-centered representation; no untransformed multiplier is inserted into the kinetic representation.

Uniformity over the four scalar coefficients gives the stated positive-form matrix domination and mixed estimates between two independently readout-transformed original currents. It does not give such estimates for field-dependent source coefficients or for a new operator at a different thermal cut.

The original-current denominator in equation (21) keeps `2 Re G_12`. The scalar electric remainder is exactly **minus** `(1/beta + partial_beta log lambda_0)` times the electric current. The signed mixed numerators in Section 6 retain that minus sign, and the relative square and Cauchy bounds retain the actual ratio of `G_11` to the full current norm. That ratio is not replaced by one or by a cutoff-uniform condition number.

The complete original electric source already contains its internal differentiated density and higher odd terms. The additional ordered differentiated-density, cubic and transported-curvature residuals are not thereby identified as constant-coefficient members of this family. Their exact source placement and their relative norm remain separate obligations. The finite Gram floor alone does not resolve those obligations, the heavy Ward sign, the tuned trajectory or B08.3.3.

## 5. Independent replay and supporting exact calculation

I inspected the verifier and independently ran:

```sh
python3 -I -B verify_reader_closed_current_gram.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache
```

The command exited zero with **PASS354**: eight immutable-source checks, 98 original spinor/adjoint checks, 141 complete density and higher-hole checks, 86 Gram/original-normalization checks, and 21 constant/original-reader-sign checks. It retained all 64 states of six canonical modes, all four spinor outputs, all four independent reader columns, and nonzero one-, three- and five-hole terms. The density and its derivative had 1,866 and 2,047 nonzero entries, respectively; ten complex coefficient vectors were checked. The reported proof, verifier and manifest hashes match Section 1.

Separately from that replay, I constructed a different rational six-mode full-density fixture with nonzero pairing and a noncommuting density derivative. Ninety-six exact assertions checked the complete higher-hole output split, its `gamma_0` cross orthogonality, within-copy Gram preservation, and the coherent adjoint anticommutation. That independent calculation retained 1,866 density entries and 1,859 derivative entries. Both finite calculations support the algebraic steps; the arbitrary-volume argument is the proof and its pinned donors. Neither finite calculation is interacting gauge quadrature.

**Review signature:** `/root/rg_supplier`, OpenAI ChatGPT, GPT-6 Astra Pro. Accepted against the four frozen SHA-256 values in Section 1, with the full-source, original-normalization and unchanged-score boundaries above.
