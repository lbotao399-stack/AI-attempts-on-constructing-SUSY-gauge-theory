# Evidence for the reduced differential

## Upstream inputs

The seven files are under `n1/research/overlap_adjoint_20261205` in the upstream repository. Each line range refers to the blob at the review commit. The register checks both the Git object ID and equality of the source bytes obtained with `git show` at both commits.

| Revision | Commit | Root tree | Research subtree |
|---|---|---|---|
| Review | `4389351951c3d0d7d885a6ddcad02f286ae80fcb` | `3d6dce8f3538d97b800c3a3c023296ff5e2c9817` | `481678024deea8076e206f38dd8fd4629da818c6` |
| Manuscript | `0d9f05203b3f9541830535dd9acb488aef6368af` | `0cf44c018727890f548494783c5cb69fa5fa7d65` | `033b76be1fc0f345610cd3ab0d8ac5bc4045f0d0` |

| Name | File | Lines used | Git blob at both commits | SHA-256 |
|---|---|---|---|---|
| Spin | `overlap_schedule_symmetry_dec26.md` | 56–157, 468–595 | `3d37f7dc1b91786a7556e9a66f32785911267f97` | `8337f75cc5bba773708d08f52adad49a2e6ff09e918d151ca6402015c18c5e82` |
| FE | `overlap_schedule_field_equations_dec26.md` | 387–400 | `674823e519b703f01a1f50f78ac91f3258a65b38` | `dc40a2e5954d0fadda16b359f19401672020b173500238e59b241bf04bfea463` |
| Short | `overlap_schedule_short_distance_dec26.md` | 57–132, 170–199 | `405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2` | `a337a9e26fa384f3ec89907ce4485a22a96a5c0bbb1d52a98c5d4c165555c872` |
| Charge | `overlap_schedule_charge_equivariance_dec27.md` | 125–139 | `774f7d196de902755b396a1c8f978bb5ead849b0` | `8f5c8adc09ec994d1ab455a2ba4406ae74d7d8bf89862641cdaf8d26a0cb4c21` |
| Curl | `overlap_curl_identity_dec27.md` | 36–112, 382–394 | `f37f07a161c5b09b9a96e44e9a544a7c2a681d17` | `da12f533748983baec9780496ca35bac1adab60d1a233bb9649bcfb66c978b7d` |
| Expansion | `overlap_schedule_expansion_dec27.md` | 45–109, 397–435 | `d30933e9051322c756825cefb24e514532ac7276` | `705d8c07353eeda7e88a490f1649423d5fe2ffbe7e50178e2763db6f1ff1b4d5` |
| Ring | `overlap_chiral_ring_relation_dec27.md` | 38–65, 88–308 | `4629843c811d36c8e112872260f01e1b62331204` | `a2fa6a172f34be6e54edc68c1d7c902b99b04fa3e90bf00d6590c301e000eafd` |


## Publication check

For each of these seven objects both hashes also agree at the integration base `51a7771af59b0ac58b00a91508f44b005a9c5887`. The exact paths and file hashes are in [UPSTREAM.sha256](UPSTREAM.sha256).

The [manuscript](First.md) contains the two field theorems reviewed in [Review](Review.md), with the proposed explanations of the truncated translation commutator, the curl lower bound, the zero output at the shell endpoint, the chain estimate, the sign test and the forward certificate incorporated. The review refers to the pre-edit text. The longer draft included a separate application after §5. That application falls outside the reviewed claim and is omitted here.

The shell generation argument uses two odd operations. The choice of a largest reduced scale, its initial tests and the target at order 14 were also considered in a parallel internal AI calculation. The proofs here give the needed arguments directly. The Cartesian integer witnesses and the product consequence are later editorial additions outside the original review.

## Finite evidence

All four standalone Python computations used Python 3.10.12 with assertions enabled on CPU. Each original script and captured output was matched to its execution record by SHA-256. The replay commands appear in the [overview](README.md). The files contain no cutoff ensemble data.
