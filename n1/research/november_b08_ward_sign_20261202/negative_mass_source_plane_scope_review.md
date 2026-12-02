# Source, normalization and scope review of the complete current-plane estimate

Human operator: 李博滔. Distinct source and scope reviewer: ChatGPT GPT-6 Astra Pro, `/root/rg_supplier`. This is an internal AI review, not external human refereeing or proof-kernel certification. The source-plane derivation is attributed to `/root/ward_mass`; the physical Gram-floor contribution is attributed to `/root`. This reviewer independently checked the source bytes, the final claim and its integration boundaries.

The scientific input is PR #292 at `9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad`. The native donor files are read at `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`; the primary November source is read at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`. Current instructions were read from main `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`. Live Issue #150 was read: it remains open and assigned to `lbotao399-stack`. This review does not change that ownership or the existing B08 acceptance.

## Decision

**Accepted at the stated source-plane scope.** The frozen proof establishes the complete electric/magnetic short-time coercivity and both inverse-form estimates, the actual finite-cutoff physical Gram floor, and the kinetic, centered-score and plaquette form bounds for every complex scalar combination of the two complete currents. The domain is exactly

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
-\frac34\le m\le\frac1{2592},\qquad \beta\ge1.
\]

The two coefficients are complex numbers for each cutoff and may depend on that cutoff. They are not arbitrary functions of the gauge field, position or RG history. Estimating this current plane leaves the complete physical theory and the original current definitions intact; it does not close the full generated RG source algebra.

## Seven immutable source audits

I independently fetched all seven manifest sources through the connected GitHub service, recovered the exact bytes matching the returned Git objects, and stored them in the immutable source cache. The final integrity pass checked every declared byte count, Git blob SHA-1 and SHA-256. A Git blob check hashes the exact header `blob <byte length>`, a zero byte and the complete original bytes.

The exact repositories, paths, commits and source roles are in [negative_mass_source_plane_sources.json](negative_mass_source_plane_sources.json). The independently verified hashes are:

| Source | Git blob SHA-1 | SHA-256 |
| --- | --- | --- |
| `complete_current_short_time_lower_bound.md` | `4512df67272327851a26cf643faaedea4158a4e0` | `31c10f08c89bc44994d7b432a8258701414461ebb832a3abc5acd49afec59153` |
| `complete_unpadded_source_energy.md` | `47e722dad64937daeee5eb2ed31ab0a076bca24a` | `246147a5bea717fa886a45459ff773294f9f99149630527218ff694c3575ed34` |
| `local_haar_current_transport.md` | `820f674de16035775130b823a60c11758a490cfb` | `50105e8004662e81ce08fc589672b4caa4a6a631265adea99ba327c8f105c490` |
| `actual_current_logarithmic_normalization.md` | `6ddfebdf8bf9503cf610cc08bca8af00546bdbca` | `1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc` |
| `complete_adjoint_bilinear_and_score.md` | `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7` | `9f023ec3fdf721876e3634f00f7443f1390bb7ff453d1df3f03530e75fce6b81` |
| `negative_mass_actual_current_moments.md` | `d2f5ae701d9a543cf0525137374889a0ba318a21` | `71c2ae46c96e708d7595d66c8ce3a7eb2b7d5eaccf724ad49bcfc77e57b7f9dc` |
| QCD `proof/YM/Massive/Target/Calibration.lean` | `8302b0a7d1e41c3c48877bc86c54815501490b69` | `847cf32f30bbff346e5a2209d9ec85651006b9247ced9f709e3795ffce2364d7` |

The primary Lean file was read, not merely hash-checked. `SourceRead.TaperHol.test` reads the marked/unmarked density ratio near identity; `TaperHol.Matches` also demands local invertibility and matching jets (lines 99–105). `Calibration.Transported` requires the actual cutoff marked density, its transport on the same run, and matching at the common calibration scale (lines 167–171). These are definitions and required laws. The present Majorana estimate does not prove the QCD calibration system, import a Dirac-flavor theorem, or establish those transported matching conditions. Its explicit claim is the native source-bearing estimate.

## Physical source and normalization checks

The marked middle expression retains the original magnetic source and the full electric anticommutator. Every electric derivative acts on the spatial Wilson weight, the entire canonical density and the original creation/annihilation coefficient. The different coherent orders, internal density derivatives, higher Fock terms and coincident contributions remain. The canonical/hopping normalization cancels the same full scalar factors as the pinned source. There is no extra gauge-coupling division in the source units.

The enlarged mass interval was checked explicitly. On it, the complete one-particle matrix obeys `I/4 <= B_m <= (7+1/2592)I < 8I`. The full complementary-occupation products and both pairing factors therefore retain the `exp(40N^3)` density/inverse budgets. The one-bond and two-incident-bond derivative budgets remain `24 exp(40N^3)` and `48 exp(40N^3)`. The proof does not extend the narrower printed donor interval by citation alone.

The electric lower test is an additional actual source calculation. Its positive overlap is exactly the proof's equation (12), including the coefficient `8/beta^2`. Equation (14) uses the genuine positive Wilson convolution and its exact commutation with the original derivatives. The displaced-link cap checks the outgoing derivative and the incoming derivative separately before bounding their sum. The cap is used only to lower-bound an auxiliary nonnegative integral; every physical gauge integral remains over its original complete domain.

The electric/magnetic cross pairing vanishes by the full four-output Clifford contraction and the literal link support of all four magnetic clover leaves. The surviving derivative direction differs from both plaquette directions. This argument uses neither a continuum Bianchi identity nor a field equation. The filled-state and one-hole test calculations do not remove any occupation from the physical source or its norm; all orthogonal higher-hole contributions remain in the complete operator.

Both terms in the electric test are retained during inverse smoothing. The force term uses all four distinct original links of each differentiated plaquette; the derivative term uses the full convolution and its exact commutation. All other link smoothing factors remain. The argument consequently proves the required test-vector form domain without asserting that a general half-conjugated path word is bounded. Both outer `M_g` factors and both ordinary `K` factors survive the two physical test pairings.

For complex scalar coefficients the coherent adjoint conjugates the coefficient pair. The final proof treats the two inverse forms separately and does not assume a fixed complex source has a symmetric left/right spectral measure. Its explicit exponential-tilt argument gives the retained coefficient `16/5` on the two original unequal arcs. I checked this point and the separate electric and magnetic adjoint identities in the final proof.

The physical Gram floor uses `Tr_phys T^2 <= exp(86N^3)` and the original identity `Z_N=Tr_phys T^N`. Keeping the remaining factor `||T||_kin^(-2)` gives the proof's equation (27b), and hence

\[
\langle\Phi,\Phi\rangle_t
\ge e^{-2640N^4}\beta^{-80N^4}(|v_1|^2+|v_2|^2).
\]

The arithmetic `2566=2400+86+80` and `2566+2640(N-4)+1=2640N-7993` was checked independently. The normalization is the actual signed-law partition represented by its original positive transfer. No absolute-Pfaffian or regular-reference ratio is inserted, and no equality between physical and kinematic top eigenvalues is used. Positivity of a slice density or physical thermal trace is not promoted to pointwise positivity of every many-time Pfaffian.

The kinetic presentation uses the same polar transformation on the transfer and every complete source. Spatial translations and proper cubic rotations act on both source components with the same complete spinor law. This justifies the original `3N^3` averaging factor for every scalar coefficient pair without exchanging the temporal axis or changing its antiperiodic seam. The resulting inequalities are positive forms relative to the entire actual thermal current Gram, including mixed directions.

## Verification and final frozen bytes

The final author receipt reports **702 exact assertions**: 8 manifest/source checks, 50 spinor/adjoint checks, 245 complete canonical-density/source checks, 96 clover/incidence checks, 63 gradient/constant checks and 240 outer-factor/complex-spectral checks. Its finite canonical fixture contains all 64 states of six canonical modes with nonzero pairing; it is a finite algebra check, not a replacement of the lattice Fock space. The receipt also records all 24 clover leaves, 2,835 spatial plaquettes across the geometry fixtures and periods 36, 39, 42 and 96.

This reviewer read the proof and relevant verifier sections and executed a separate integrity pass: **7 Git blob checks, 7 SHA-256 checks, 7 byte-count checks, all 4 author artifact hashes and all 3 receipt-to-artifact bindings passed**. The receipt's group sum is exactly 702. I did not repeat the full scientific replay assigned to the distinct mathematical reviewers, and do not claim its execution as my own. The finite receipt does not certify the all-volume theorem by itself, an interacting Haar evaluation, or a Lean build of this new result.

The distinct [mathematical review](negative_mass_source_plane_independent_review.md), by `/root/acceptance_audit`, independently executed the supported command and confirmed all 702 assertions and seven source audits. I checked its final SHA-256, `2bf712d54767f76091bfc9b98916fa3fc88dd375e1eb9658e29a724294c3b703`, against its 9,272 bytes. It accepts the same source-plane and physical Gram-floor scope and retains the stated Ward-sign limitations.

| Frozen artifact | SHA-256 |
| --- | --- |
| `negative_mass_source_plane_coercivity.md` | `73bd160ff6cbde07ca7561f9e8b87f20bdcd1562a4aa72e9f2838c39b721cb78` |
| `verify_negative_mass_source_plane_coercivity.py` | `8271e1cfa5308cd0b245b9fac51370eceeab2328751c04f0f1bf1fe56ee902d2` |
| `negative_mass_source_plane_sources.json` | `25e190a593f237c8eb41541b38729905b5a5c6aadd47ebd9ac333d344caa8d44` |
| `negative_mass_source_plane_receipt.json` | `3b3c4c424e5cb51a0845fac0698a984a2973b5a5f5934ce787df96409635a68b` |

## Preservation and prior receipt correction

No frozen proof, verifier, source manifest or prior review was edited by this reviewer. The new packet is additive. Final publication must use the checked current parent tree and verify every untouched parent blob; this source review does not claim to have inspected an unpublished commit or a complete local checkout.

I independently fetched a pre-existing receipt discrepancy at the scientific input commit. `continuation_scope_review.md` is Git blob `eb159e38fba4814a7edffd0aad9326b8932cfa0b`, with its final SHA-256 `737175a208d3aa8ff20ebe1bbd2e6fd7a54f15a60d0b941dc8834ad836b2b0da`. The prior `continuation_integration_receipt.json`, blob `591e3c55e655375c729d42a681d2342a42a187ca`, still records the review's earlier pre-final SHA-256 `1862523bf06a85bade9611b0fab2b553002c400b5fbe1b58f32d19d6e962d9b6`. The prior receipt itself has SHA-256 `b72126042c6b3500e8e4949c5b3043b586cb56a75121b05d3a45f2e7e539d81a`. The other ten entries match the preserved local packet. The coordinating integrator will record this explicit correction in the new integration receipt and appended README while preserving both prior files. It is a metadata correction; no scientific result or review decision changes.

## Acceptance boundary

The explicit physical floor is allowed to depend on the cutoff. It is not a cutoff-independent conditioning estimate, a uniform electric/full-current norm comparison, or the original Ward fitting-determinant guard. The normalized transport-error, centered-score and plaquette bounds tend to zero on the stated logarithmic ray; the intermediate logarithmic kinetic moment itself does not tend to zero.

The complete electric current already contains its internal density derivative and higher Fock terms. The additional differentiated-density, remaining Haar-derivative and cubic residual columns in the original ordered Ward identity still require their own exact source identification and placement estimates. Arbitrary field-dependent source coefficients, native same-history RG next-input closure and fixed-support higher kinetic moments are not supplied here.

Both original histories and every original thermal image remain. The signed negative Ward numerator at every required cutoff, a physical tuned mass, the compatible interacting trajectory and the unchanged milestone acceptances remain unproved by this packet. No score increment or criterion change is accepted in this review.
