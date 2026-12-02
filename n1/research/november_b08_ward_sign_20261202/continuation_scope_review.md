# Integration and source-preservation review of the PR #292 continuation

Task `cliff40-16`, Issue #150, Wilson–Majorana B08. Human operator: Li Botao. Distinct integration and source review: ChatGPT GPT-6 Astra Pro, `/root/rg_supplier`. This reviewer did not derive the two packets accepted below. This is an internal AI review, not external human refereeing or formal proof-kernel verification.

**Integration parent: `510bba3054d5e6e555561947b875ad2d2da67017`.** The parent advanced during this review from `731ea6968ccb6b9f9aaf82b65c20de86a95c8619`. I fetched and read the new compact-sign, compact-margin and current-domain notes before reconciling the scope. The live Issue #150, its owner and PR #292 were also checked. The current main instructions were read from the selective mirror of `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`.

## Decision and reconciliation with the concurrent parent

**Accepted for integration at the stated scopes:**

- [Complete source-map determinant](complete_source_map_determinant.md): exact raw and normalized canonical/hopping determinants on the entire finite slice Grassmann and Fock matrix algebras, with the original Berezin Jacobian and contacts.
- [Near-flat two-history obstruction](near_flat_two_history_obstruction.md): a positive contribution of the original numerator on full open product-link neighborhoods of two distinct near-identity histories, at every required finite period.

The parent already proves actual current positivity throughout `m>-1`, a complete compact limiting matrix margin greater than `1/4`, and a negative actual integrated numerator at each fixed period for all sufficiently large stiffness, without a usable uniform threshold at `beta=4 log N`. Those results remain credited to their existing files. The source-map note explicitly identifies its determinant certificate as the additional result; it does not reclaim the mass-domain extension. The separate parallel Maxwell `1/6` packet is not part of this publication. Its zero-mode convention differs from the compact one, and its overlapping method does not improve the already published compact `1/4` certificate.

The near-flat obstruction is compatible with the parent's fixed-period eventual negative integral. A positive restricted contribution does not determine the unrestricted sign. No source, probability law, scoring criterion or milestone status is replaced by either new packet.

## Immutable-source and preservation checks

I independently fetched all **10 distinct pinned files** used by the final two manifests, recovering the exact source bytes matching the returned Git blobs. The isolated Python integrity pass then recomputed SHA-1 of `blob <byte length>`, a zero byte and the original file bytes, and separately recomputed SHA-256. It verified:

- **12 manifest entries** against their Git blob hashes;
- all **6 declared SHA-256 values**, with SHA-256 additionally computed for every distinct source;
- all three artifact hashes embedded in the final source-map receipt;
- the final source-map receipt's 660 checks and near-flat receipt's 357 checks;
- five frozen proof/verifier/receipt files byte for byte between the two remote parents, and all three of those files present in the local selective mirror against the new parent.

The complete source lists are [complete_source_map_sources.json](complete_source_map_sources.json) and [near_flat_source_manifest.json](near_flat_source_manifest.json). The following SHA-256 checks supplement the four source-map-only files whose manifest advertises Git blobs rather than SHA-256:

| Source and immutable commit | Git blob SHA-1 | Independently computed SHA-256 |
| --- | --- | --- |
| `full_physical_chi_faithfulness.md`, `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | `ee95a1b141c71ea87b3517a13e53c56088ebb60c` | `e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17` |
| `source_transfer_theorem.md`, `74550a0e38db543b07de0ee34fc4efd85aec0222` | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` | `2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3` |
| `signed_mass_transfer_boundary.md`, `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | `5505e61ed4326ebadd3e537e5408bbbfdee324da` | `4c9edde331c89a889dc235e0963b2a290614afae04bac08ee0ce5c687c359a0b` |
| `compact_mass_domain_and_current_positivity.md`, `510bba3054d5e6e555561947b875ad2d2da67017` | `593f72a6af25a2f269276baf11e03be727cd3e24` | `03c90418d76b9bebbf4d306e64b33ed5cb1538ece6059f6df0521ae9fc538b3f` |

The five unchanged remote baseline files are `wide_negative_thermal_comparator.md`, `verify_wide_negative_thermal.py`, `wide_negative_thermal_receipt.jsonl`, `fixed_negative_face.md` and `full_spectral_sign_ambiguity.md`. The first three are also present locally and remain byte-identical. The latter two were read from their immutable source caches and were outside the local edit scope.

An independent GitHub comparison of `731ea6968ccb6b9f9aaf82b65c20de86a95c8619` to `510bba3054d5e6e555561947b875ad2d2da67017` showed one descendant commit and fourteen changed paths. Its only modifications of pre-existing files were the generated index and an 80-line append to this directory's README; every other path was a new compact-packet file. The present integration must retain that parent tree and its complete README addition. The final publication receipt must check the resulting whole tree; this pre-publication review does not claim to have inspected an unpublished commit.

## Complete source-map normalization

I read the original graded coherent source map, including its complementary Berezin ordering, coincident contact and canonical/hopping convention. The proof uses the complete `2^(2q)`-dimensional source algebra and all `2^q` Fock states. Multiplication by the full Grassmann exponential is unipotent in degree order. Complementary Berezin monomials then give every Fock matrix unit with the original signs. This proves modulus one for the raw canonical map without a fermion-sector restriction.

The complete density determinant is `(det B_m)^(2^(q-1))`. Left and right normalization on the entire matrix algebra contribute `(det F_m^can)^(-2^q)`, giving exactly `(det B_m)^(-2^(2q-1))`. The calculation retains both pairing exponentials and the scalar `det B_m` on every Fock state.

For a source monomial of degree `k`, the original hopping-to-canonical change contributes `(2 kappa)^(q-k/2)`. Summing the degrees over the entire source basis gives the raw hopping exponent `q 2^(2q-1)`. Combining the density normalization with this exponent gives `(det B_hopping)^(-2^(2q-1))`. I checked these exponent identities and the verifier's complete-monomial normalization checks. No scalar Jacobian or odd-degree source rescaling is omitted.

The source map is explicitly not an algebra homomorphism. In the source's one-mode convention, the joint normalized insertion differs from the product of separately normalized insertions by `-b^(-1)I`. The complete map, rather than a product of separate field maps, is used throughout. All higher contacts and odd coherent orderings remain.

These are determinants of finite linear maps at a spatial gauge configuration. They are not determinants of the physical two-by-two Ward matrix, nor assumptions that a full many-time Pfaffian is nonzero. No inverse or absolute-value replacement of the physical Pfaffian is introduced. The source-map determinant bounds are not represented as cutoff-uniform singular-value or current-correlation lower bounds.

## Near-flat fields and the two independent histories

The near-flat construction uses exact compact SU(2) links and the original anti-Hermitian generators. All four based clover leaves in every plane and the full spinor matrices are retained. All fine momenta enter the full singular-floor and Pfaffian-orientation argument. Spatial momentum zero enters the leading source coefficient because of the unchanged complete spatial translation sum; no physical mode is removed. Both temporal arcs retain the original antiperiodic seam.

Conditional division by a field's vacuum coefficient is used only on the established invertible positive-Pfaffian neighborhood. Outside that neighborhood the original source functional remains its undivided polynomial expression, including kernel strata. The source units are the original bare canonical reader units, without an extra division by the gauge coupling.

I independently expanded the original reader identities for two different histories. Before exchange, the complete numerator bracket is

\[
\begin{aligned}
 s_2(U)\tau_1(V)-s_1(U)\tau_2(V)
 ={}&2\big[(\partial_0^c p_+)(U)(\partial_0^c Q_-)(V)
          -(\partial_0^c p_-)(U)(\partial_0^c Q_+)(V)\big]\\
 &-4\big[(\partial_0^c Q_+)(U)(\partial_0^c Q_-)(V)
          -(\partial_0^c Q_-)(U)(\partial_0^c Q_+)(V)\big].
\end{aligned}
\]

The final proof and verifier retain the second line. It cancels under history exchange in the original product integral, and at the proportional leading rows of the construction, but need not vanish for a general unsymmetrized pair. The proof uses the original `s_i(U) tau_j(V)` expression, with both orientations positive near its two distinct centers.

The neighborhoods around `U(epsilon)` and `U(2epsilon)` are full product-link open sets with positive product Haar measure. They do not impose equality of the histories. Both leading brackets have coefficient `144(f^2-g^2)>0`; the full-gap analyticity and continuity justify the open sets. Their size may depend on the fixed period. No uniform-in-period epsilon threshold is claimed.

The original integrated readings use the same signed partition in each history, so the raw Ward numerator retains `Z_N^2`. A conditional negative determinant inside the constructed region is not confused with an integrated reflected norm. In particular the new positive restricted contribution neither contradicts the parent's integrated positivity theorem nor decides its unrestricted negative numerator.

## Verification attribution and final bytes

This review independently checks source retrieval, hashes, scope, source normalization and integration boundaries. It does not repeat the full algebra replays assigned to the distinct mathematical reviewers. The final author source-map receipt records **660 exact assertions**, 336 complete source coefficients, 12 complete source-map determinants and 6 source blobs. The final near-flat receipt records **357 exact assertions**, all 24 based leaves, 88 finite antiperiodic inverse entries and 6 source blobs. The distinct [source-map mathematical review](complete_source_map_independent_review.md) independently executed the renamed command and all 660 assertions. The distinct [near-flat mathematical review](near_flat_two_history_independent_review.md) independently executed all 357 assertions, including the final independent-history correction. I checked both final review hashes. These checks are finite algebra certificates, not an evaluation of the unrestricted interacting Haar integral or a Lean build.

| File | Reviewed SHA-256 |
| --- | --- |
| `complete_source_map_determinant.md` | `b040f9387c1da40302559c961ac3acaa8c23e54f3ef44088d3ae35f8d231d296` |
| `verify_complete_source_map_determinant.py` | `880ba977ab510a100d37ba8d9a592e6f86e5be14accc03ae5c285e1a65029aa3` |
| `complete_source_map_sources.json` | `6208b8a24a311eb5bbd632c310c70ccee3df08333c6814ae12b47f36330e2ea6` |
| `complete_source_map_receipt.json` | `9bec8c6cdae65e2638bcd023c966a2ad499fb6d4df0950e0a685e222a458c4d8` |
| `near_flat_two_history_obstruction.md` | `602967e9ba40e936cc1b02418bb8bbf96a92598f8ceadf074973c518bc91d675` |
| `verify_near_flat_two_history.py` | `15fb5fd35d21545a41cb54f5f5f06a87382f044f14a013266d3701ff2fb7757c` |
| `near_flat_source_manifest.json` | `28a02a53653b60364840f1edff1d0edb793972fd10d8cdbbe466fb9db05d937f` |
| `near_flat_two_history_receipt.json` | `59eb3062536f74389a8d73f7a01c14a172de6c18ff456a3f2da679f97732908b` |
| `complete_source_map_independent_review.md` | `c7c00641d9067e2a1b4ca80f6963ce74460cc350e10f07a4c0da50591e2705de` |
| `near_flat_two_history_independent_review.md` | `0c57beccc595d45d765a3766785afc7875d62d71ae987e2f8f3f08337eba3fa7` |

No source-integrity, field-retention, normalization or independent-history blocker was found in these final bytes. The actual signed current comparison at `beta=4 log N`, the fitting-determinant margin at a physical root, and a compatible critical trajectory remain open under the unchanged acceptance criteria.
