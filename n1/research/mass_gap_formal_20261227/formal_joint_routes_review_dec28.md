# Integration review of the two continuum routes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` performed the integration.

**ACCEPT for source compatibility and preservation of prior review scope only.
H1 and U1 remain open. No scoring decision.**

I reviewed [`714b73761cf0d26bc0064e09d6cc461003599b4e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/714b73761cf0d26bc0064e09d6cc461003599b4e),
tree `1f2e0b0aa90d5ef233a04f045e162bf2fb94e54c`,
under `n1/research/mass_gap_formal_20261227`. The merged `XuGap`
subtree is `d880e2b6ea5e4eebd786abb8f96475b28cf66553`. The underlying
paper is [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Revision | Commit | Evidence blob |
|---|---|---|
| First parent | `78ebceffe06c7cb1277227a9e40d1b7977742a79` | `f9d2ec839594d916e47bcd755d3b56b3ff6fcdab` |
| Main | `ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8` | `e201ebb70f66230a0f83d71b7ff04890b3ebc2ab` |
| Merge | `714b73761cf0d26bc0064e09d6cc461003599b4e` | `73a1612154354f7ac87e92d39f3528f947b3783a` |

## Source and evidence checks

Using `git show`, `git ls-tree`, `git cat-file`, `git diff` and Python,
I compared both manifests with their pinned sources and reviews.
All 918 main modules retain their exact names and blobs. The parents
share 674 module names, with 672 identical pins including the two
foundations. `LocalBoost` and `MeanTensor` denote different files
on the two branches. Main keeps those names.

All 670 shared `XuGap` blobs match the reviewed
`36ed29a85b0b386c1b44f235786eaea7636674d1` snapshot. This includes the
298 modules added since `5ceadb3f1143754dc496b005bf1a521f9017a4e3`.
I traced those 298 and the next 249 to the prior review inputs,
including the four radius-weighted corrections at
`ac1651a505dc44b38ac92f57623b9e3e871f871f`. This accounts for
547 supporting modules. The 249 additions to main comprise 212
unchanged files at their original paths, two unchanged files under
new paths and 35 files with identifier or import changes.

[Evidence](evidence.json) retains all 44 main review records and all
52 first-parent records, giving 58 distinct entries. All 41 evidence
rows and their 1,542 distinct theorem names are unchanged. Completion
remains null. [XuGap.lean](XuGap.lean) at
`a2d8121bfb533b3b0c72ca8a6167a852b14c9b10` appends 14 imports to
main's 47. I traced all 1,167 pinned modules and checked that local
imports precede their users in the manifest. Each branch module's
imports agree under the two path changes. The source contains 4,579
distinct axiom requests matching theorem declarations, including
727 in the additions. Lean elaboration and replay are separate.

## Identifier correspondence

For every first-parent file I recovered the exact original bytes by
reversing the following whole-identifier changes and the two module
imports where applicable. I checked the 97 affected lines, including
qualified names, projections and axiom requests. The `aligned` field
of `OrientedSite` keeps its name. The target of its type changes to
`SpinFrame.spinAligned`. The statements, hypotheses, proofs and
choice of imported definitions are preserved at source level.

| First-parent declaration in `XuGap` | Merged declaration | Module |
|---|---|---|
| `SpinFrame.component.low` | `SpinFrame.component.lowComponent` | ReferencePower |
| `MultipletChart.fluctuation` | `MultipletChart.scalarFluctuation` | ScalarSource |
| `MultipletChart.axial_parity` | `MultipletChart.axialState_parity` | AxialSlots |
| `SpinFrame.aligned` | `SpinFrame.spinAligned` | AlignedSpin |
| `dottedPower` | `dottedMonomial` | DottedPowers |
| `dottedPower_line` | `dottedMonomial_line` | DottedPowers |
| `PointMultiplet.axial_scale` | `PointMultiplet.axial_homogeneous` | PolarCurrent |
| `PointMultiplet.primitive_ray` | `PointMultiplet.primitive_symmetric_ray` | PolarCurlRead |
| `dottedMap_unit` | `dottedMap_basis` | PhysicalRotation |
| `SpinKinematics.columns` | `SpinKinematics.referenceColumns` | PhysicalRotation |
| `spinUnit_time` | `spinUnit_ray_time` | RestAxes |
| `boostFactor_square` | `boostFactor_half_sq` | LongSpin |
| `SpinKinematics.longitudinal` | `SpinKinematics.longitudinal_action` | LongSymbol |
| `PointScalar` | `InvariantScalar` | ScalarChannel |
| `capTurn_det` | `capTurn_proper` | ProperTurn |

## File correspondence

Historical review paths and blobs refer to their listed proof commits.
Use this table to locate the same results in the merged tree.

| First-parent module | First-parent blob | Merged module | Merged blob |
|---|---|---|---|
| `AlignedBoost` | `5dacf36d544bcfa01ae6dce8626455b7e1b82692` | [AlignedBoost](XuGap/AlignedBoost.lean) | `9d23f72400285bfbb495138a23a3f4b9ac7598c3` |
| `AlignedSpin` | `e9c014fa8bffb87859c2aeb225a66a1ed4e49e1b` | [AlignedSpin](XuGap/AlignedSpin.lean) | `1b4f9e4d33d64e188c700e1ae86a003ad3f4684e` |
| `AxialSlots` | `1819ed1465512556d623684bce0e9c8e0c9311c3` | [AxialSlots](XuGap/AxialSlots.lean) | `f9ffb936386e6f7376d18ee0ea02f66904c14772` |
| `CenteredFrame` | `945913c00d98bb7f80e2f0b5e2d44bf1733008de` | [CenteredFrame](XuGap/CenteredFrame.lean) | `dfaeb2aa68b15522c3f7543f7f4fb5d90a58827a` |
| `ChiralProduct` | `6557c45f48bb7be3dd55cc1ca52c761d044f7572` | [ChiralProduct](XuGap/ChiralProduct.lean) | `a7edbc95e73ead97d204540ae67775f31e4e1444` |
| `DottedContent` | `7ba42fd077380727919c156354eee95d380d9b1a` | [DottedContent](XuGap/DottedContent.lean) | `d47b6a705f299da9afdf028dfd5621e8d6fbb1b5` |
| `DottedCopy` | `2efe799ffcab39daaffd2b0832c8fe78d0461c6a` | [DottedCopy](XuGap/DottedCopy.lean) | `33f2f39349a300949463ec96310d58f611f7453f` |
| `DottedDiagonal` | `243d814c2bd1388474bbd4643c921cc317314528` | [DottedDiagonal](XuGap/DottedDiagonal.lean) | `f2ec6b576404d1ead0e5d64b0bfd10d9751ed63e` |
| `DottedPowers` | `ccb9931582e496d3c0fd2eb461647dbe9b4c8ef1` | [DottedPowers](XuGap/DottedPowers.lean) | `e1b11f03cb4d01a326910e2da9c133f3e148e868` |
| `DottedTensor` | `4359054b069498e591970f79da726cc2c827e80c` | [DottedTensor](XuGap/DottedTensor.lean) | `539ef121dcd59e50fc3393dbc645345f84ba3a7a` |
| `HalfComponents` | `0075cf47d87eb2cc273dbf75e2cc71a332e67559` | [HalfComponents](XuGap/HalfComponents.lean) | `ad0c79c81a92666cea4dd62191bb24c52e6341d6` |
| `LocalBoost` | `d321c9f0770da50965c5080385f558a2f2bdc594` | [AlignedPointBoost](XuGap/AlignedPointBoost.lean) | `d321c9f0770da50965c5080385f558a2f2bdc594` |
| `LocalRotations` | `5303db673e3be80cfa08e22a32c89be5503a4ca6` | [LocalRotations](XuGap/LocalRotations.lean) | `7b1e2d34849686efb68a976df105407d0172ad0c` |
| `LongSpin` | `b1bb5c293b181e6d7d3f32828a3030b65238e270` | [LongSpin](XuGap/LongSpin.lean) | `4a6bcd6e1f24dabb89448f79ccdbd5db5c4c9226` |
| `LongSymbol` | `ad61908642585972d7c4e5533d1e426018b2b7b4` | [LongSymbol](XuGap/LongSymbol.lean) | `c71b2cbc82ec846c7a4f3195f6cb65c7faa1814f` |
| `MeanInsertion` | `37b5e3fac076c71e0ac19e23133faed4b65f91d8` | [MeanInsertion](XuGap/MeanInsertion.lean) | `ca4ca2b6d408fa5f1808b277c63b95fe97b2b0e6` |
| `MeanTensor` | `406e88b2471e56c76fd69a4fb5fdf66fed18c731` | [MeanTensorRead](XuGap/MeanTensorRead.lean) | `406e88b2471e56c76fd69a4fb5fdf66fed18c731` |
| `MovingDeterminant` | `e7ea3879a1ebc0e1661f4404ccad53ce6294d9e9` | [MovingDeterminant](XuGap/MovingDeterminant.lean) | `c0071ec68403440830320985dadcb718307fa659` |
| `OrientedSite` | `129101ebb798ae7088d3400c4579b83b07b45018` | [OrientedSite](XuGap/OrientedSite.lean) | `be50f0570485daae64f684fd4bee5fb560d20d90` |
| `PhysicalFrame` | `4f9ab73b2010e1dce90561bff5c9b93d3de9217f` | [PhysicalFrame](XuGap/PhysicalFrame.lean) | `ca50b73b15904482803d0321291692b3d62b19f1` |
| `PhysicalRotation` | `0f78d88ea582987027917fef39e68df1deff6d84` | [PhysicalRotation](XuGap/PhysicalRotation.lean) | `a14e1efabeea43ffe5928d26a79d7c165c55afd9` |
| `PolarAction` | `0bc2ad6f1611454fc83b1f507339777c5c8b8088` | [PolarAction](XuGap/PolarAction.lean) | `23565a87a32ea54c4e0c29531ffc10d7475ce620` |
| `PolarCurlRead` | `7d347b0a44c88927a162dd0f6117808801f5740e` | [PolarCurlRead](XuGap/PolarCurlRead.lean) | `71904d0af6f61f0164986c18f82a46550d5f1955` |
| `PolarCurrent` | `3ef760aa63d1267dd90057214f00b1062d167588` | [PolarCurrent](XuGap/PolarCurrent.lean) | `55c62ef7e6fb3d9a7f170363ed4151a310f1419b` |
| `ProperTurn` | `0fb5c53c7fab94d90e724132f09179750a10f661` | [ProperTurn](XuGap/ProperTurn.lean) | `1d08362ba69802bb8c527744266b0176cd5378f8` |
| `RadialDirections` | `dff88c5326f281464dcded8d8dd310c340b44184` | [RadialDirections](XuGap/RadialDirections.lean) | `5bd391278c7240f94e94c20d76c5af8262ce1a5e` |
| `ReferencePower` | `cedeb4406efa645101ffee06729b55690effd504` | [ReferencePower](XuGap/ReferencePower.lean) | `a42b0aa65411d9c97f511fb19c30ac4b4a11cce0` |
| `RestAxes` | `dc3560874f0cbc065af01040e81d92a6fcb54f2c` | [RestAxes](XuGap/RestAxes.lean) | `643b2deee40987a17170c8cd880b92ec703b78fc` |
| `ScalarChannel` | `e30cb60c3594e2236a64c7a2ae080c9e76e228b9` | [ScalarChannel](XuGap/ScalarChannel.lean) | `ccb6a7c858e4d257ee0a5ffb00f9af412c1deecc` |
| `ScalarSource` | `1052288cc9341edc939019bda81ec0675e7a5f74` | [ScalarSource](XuGap/ScalarSource.lean) | `e461d18eb7299e7ac3c0ded5f2a247b1858a353c` |
| `ScalarVariation` | `0900849732e0f6af01c2fdeb0fc28290eba92caf` | [ScalarVariation](XuGap/ScalarVariation.lean) | `17e541b72e1d22f6e64e395c79a89c180bcbcca7` |
| `SegmentMatch` | `303a3782a506f64861691d99de4fd78582725d04` | [SegmentMatch](XuGap/SegmentMatch.lean) | `3d602057ae36122c1c41dd9195f9cd2f6d2d0a2a` |
| `SourceWeights` | `66530f72e6c88c87d7a41d9baa5229b055fadfa3` | [SourceWeights](XuGap/SourceWeights.lean) | `a17839ab5430823ad62a386d2ce3f6294e004567` |
| `SpecialTensor` | `9a7b5f82a67b6b1f000848878285fed418613d96` | [SpecialTensor](XuGap/SpecialTensor.lean) | `e82e89c63156f56ea23145a9459597c4d0c7ff66` |
| `TensorDottedFrame` | `43892143076038f65263d7a2b06d096f5bad50e6` | [TensorDottedFrame](XuGap/TensorDottedFrame.lean) | `b191da2109c622a9f393254b011dcdbf868b2980` |
| `TransportCartan` | `834bd1ae3e6b2ba76b3c0e07b058e2cb1003ccab` | [TransportCartan](XuGap/TransportCartan.lean) | `86efec82373102cf3d32ae5190f134b0330f2cbc` |
| `TransverseBoost` | `f72e619820b6a6170d1ae981d2469e8a9746ca7d` | [TransverseBoost](XuGap/TransverseBoost.lean) | `95496861b3d573556fa2b59bb03f5e99956868ea` |

Both routes retain their existing assumptions and limitations.
This integration supplies no further continuum or lattice premise.

Signed 2026-12-28 05:22 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
