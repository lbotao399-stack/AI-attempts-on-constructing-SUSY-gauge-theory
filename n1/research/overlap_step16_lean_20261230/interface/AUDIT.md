# Independent Step16 interface audit

Status: source audit and local interface draft only; no GitHub claim/write, no Codex, no full build, no proof-status update. The Lean adapter below is **not compiler-verified**. Exact source owner: PR #1639 commit `bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c`.

## 1. Exact incoming interface

`Paper.latticeCorrelation` (Target.lean:74–77) is a finite complex-linear sum over `x : Fin k → Paper.Lattice N` on the **joint** Schwartz space `𝓢(Fin k → Paper.Space, ℂ)`. Take

- `p x := fun j => Paper.position a (x j)`;
- `w x := (a : ℂ)^(4*k) * Paper.expectation β c (fun U => (List.ofFn fun j => ∑ m, Z (l j) m • Paper.latticeField (x j) U m).prod)`.

Then the exact adapter is `Step16Prep.finiteEvaluation p w`. Its application equals `Paper.latticeCorrelation ... f` by finite-sum congruence and commutativity/associativity of **complex scalar multiplication only**. Do not reorder the Grassmann `List.prod`: its order/sign is part of the exact coefficient. This preserves the actual gauge measure, cutoff, Pfaffian/Berezin orientation, full normalized expectation, all field labels, bilinear `-6`, renormalization matrix, zero-mode saturation and AP cut.

This finite adapter requires no physical hypotheses: Lean's integrals and division are total, so even a zero denominator produces a finite complex number. This is useful formal bookkeeping but **not** evidence of a normalized physical measure, nor a uniform estimate. Its elementary bound is `sum_x norm(w x)` times the `(0,0)` Schwartz seminorm and may diverge with cutoff/volume.

## 2. Established exact finite dependencies versus missing analytic suppliers

At this pin `Paper.step03` proves, under `Paper.IsCutoff c`, positivity of `latticeIntegral β c 1 / massIntegral N` and `massIntegral N ≠ 0`. It therefore supplies denominator nonvanishing (a short corollary), and separately integrability for `Tame O`. `Paper.partition_function` and `Paper.mass_ne` in Partition.lean identify that orientation. `Paper.step06` supplies the literal finite-lattice-to-Theory value equality and exact composition of block steps, for `Tame` observables. `Paper.step11` supplies the one-bilinear zero expectation after subtracting `6`, not all coincident-product subtractions. Do not duplicate these finite bridges.

`paper/claims.json` explicitly has `lean: null` for Steps12–16. There is no owner Step13/14/15/16 Lean declaration here. In particular, invoking a theorem named `Paper.step13`, `Paper.step14` or `Paper.step15` would invent an interface. Written logical order is 14 → 18a → 15 → 18b → 16 → 19a…, not merely numerical order.

To turn the finite CLMs into the required distribution, the missing supplier must identify one common microscopic/volume subsequence and the actual contact-renormalized source functional. The written route first constructs a limit on compact joint tests, then proves a **single finite Schwartz-seminorm bound for that limiting functional**, uniform over translated boxes, and extends by continuity to Schwartz. Constants need not be uniform in k. Alternatively, a common regulator-independent bound plus pointwise convergence would permit the `temperedLimit` helper, but this is a stronger supplier contract and is not automatically the exact written route. In particular Limits §5 only requires sufficiently large periods for each translated configuration; it does not state a bound uniformly over all finite periods and all Schwartz tests. A pointwise-limit-to-CLM helper is conditional infrastructure only; assuming its `hlim` and `hbound` is not a proof of the physical statements.

## 3. Main scope correction: raw Target product versus prescribed contacts

Target.latticeCorrelation contains only single-field `Z` mixing and the fixed bilinear `-6`. The written Products §§4–5 constructs additional **multi-label** local scalar Taylor subtractions, then exponentiates them with all partition/subset terms and actual source signs. `W_s^loc(Φ)=W_s(T_{w_I,z} Φ)` is equation (8); the remainder estimate is (9). These are not automatically encoded by a matrix on single `Paper.Field` labels.

Therefore a bound/convergence theorem for the **Products-prescribed functional** cannot be silently relabeled as an all-joint-test convergence theorem for raw `Paper.latticeCorrelation`. A sound first interface should expose:

1. `raw n : JointTest →L[ℂ] ℂ`, exactly the finite adapter above;
2. `ren n : JointTest →L[ℂ] ℂ`, constructed from the actual Products prescription;
3. `limit : JointTest →L[ℂ] ℂ`, from compact-test convergence followed by the proved uniform-translate bound and Schwartz extension (or a separately justified stronger uniform regulator bound);
4. a contact-support/agreement theorem, or at least `Tendsto (fun n => raw n f - ren n f) atTop (𝓝 0)` for every `Paper.TimeOrdered f` after the correct single-field identifications.

Products §4 explicitly says multi-label counterterms vanish on product profiles with pairwise disjoint closed supports and gives finite-cutoff agreement with the ordered product of **its corresponding single fields**. Passing this to arbitrary joint tests supported away from all partial diagonals and identifying those single fields with exact Target Z/latticeField are proof obligations, not definitional equalities. No need to demand that all raw correlations converge on diagonal tests when the stated Target does not require that.

`Paper.TimeOrdered` (Target.lean:244) is compact support with strictly decreasing Euclidean times. For k≥2 its support avoids every collision diagonal; compactness gives a positive time-separation margin when the support is nonempty. For k=0,1 there are no collision diagonals and singleton renormalization/normalization must still be matched separately. `Paper.SuperYangMills` (249–257) only requires the limiting identity on these TimeOrdered tests.

Off-diagonal data do not determine a unique extension: add any continuous linear functional supported on a partial diagonal (e.g. a delta contact) and all strictly ordered tests are unchanged. A fixed Products prescription can select one extension; uniqueness without this qualification is false.

## 4. Written estimates: source-level use and circularity guard

`overlap_schedule_limits_dec26.md` §§4–5 provides the relevant pre-reconstruction route: product-profile bounds, compact joint Fourier extension, uniform translates and equation (11), a finite derivative bound weighted by `(1+|y|)^(4p+2)`. Its hypotheses include the actual Products prescription and prior uniform RG/volume estimates; formalization still needs Fourier summability, dense test approximation/interchange, translated partition, and conversion of partial-derivative weighted norms to Mathlib iterated-Fréchet Schwartz seminorms on `Fin k → Paper.Space` (Pi norm versus chosen Euclidean norm).

Do **not** use `overlap_diagonal_density_tempered_dec26.md` as an unconditional Step16 supplier: it explicitly imports Fibers/Slab/Sectors, Translations, Covariance and Spacetime. Its sectorwise statement is downstream of reconstruction/full-action work. Analytic helper lemmas may be extracted without those assumptions, but feeding its final sectorwise theorem into Step16 would risk a logical cycle. Limits §§4–5 is the appropriate starting point.

## 5. Outgoing Target bridge remains separate

`Paper.IsWightman.tempered` is continuity of individual field matrix elements in one Schwartz test, not a supplied joint Schwartz distribution declaration. `Paper.IsWightman.boundary` only states the product-test tube boundary formula. Neither can be cited directly as the joint extension proof.

`Paper.QuantumTheory.schwinger` (181) is an ordinary integral of the analytically continued kernel. It is not the definition of the contact-extended distribution on arbitrary coincident tests. Identifying the new CLM with this integral on TimeOrdered tests belongs to the reconstruction/analytic-continuation bridge, and the final Target also requires integrability in the vacuum-sector variable and the sector-average identity. The finite CLM helper proves none of those.

## 6. Minimal nonduplicating work package

Safe local package: exact finite adapter + joint-test analytic extension machinery + explicit contact-prescription/agreement API. Do not modify Step03/Step06 finite measure/Pfaffian bridges, Step05 RP, Steps07–14 RG/coupling results, or claim #2018's existing work. The inspected owner has no Step16 module, and the available #2018 scope review did not identify this precise package; this is evidence of no obvious overlap, **not** a live assignment/ownership guarantee.

Acceptance boundary: compiler replay plus axiom audit for helper declarations; independent mathematical review of the actual source-to-Target and contact identification; no claim that Step16 is complete until the uniform bound, selection and contact suppliers are instantiated, rather than assumed.

## Source pins

All following blobs under owner commit above:
- `formal/overlay/Paper/Target.lean`: `3eae9ed00cd7d846fecfd394bc818743f6308a6a`
- `formal/overlay/Paper/Step03.lean`: `5ebb3b9d687433081c172cd6c1a17926b18053d6`
- `formal/overlay/Paper/Step06.lean`: `37484cdae540b50d7f1fd8ce1894db2bacf0b2e8`
- `formal/overlay/Paper/Step11.lean`: `eb9be56f62a357ac1b56c3e5abb8146bdf3635ff`
- `formal/overlay/Paper/Partition.lean`: `d440aeb6fa0d5436146f50d1f074a0e5fa3259a7`
- `paper/main.tex`: `2ea87338c853a30834ab20d4fdd4a3038fafa995`
- `paper/claims.json`: `185539d8d647c4c0a2e9d901c89b65d395f2b7d3`
- `n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md`: `6cb1cb6755310124994ad9b99596bf95b2c66336`
- `.../overlap_schedule_products_dec26.md`: `6e9b4c707fe61b3e652d119cd70eb058fc749b41`
- `.../overlap_diagonal_density_tempered_dec26.md`: `d86d12b4a6a882aa7330ddf524ee465583071b7c`
