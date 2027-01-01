# #2917 supplemental exact public YM import replay crosswalk

Parent note: `audit-2917-dependency-readback.md` SHA256 `0d8d63534a2ef6ad7dde55d3503c559ab3667196b7d31faf04cde6c846e94717`, unchanged. Packet #2917 merged `e52f6223ea9fd692d2244f2dd639a87341580bfb`.

Canonical upstream: [yang-mills-group/OpenAI-chiral-20261115](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0), immutable commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. Local upstream Git FETCH_HEAD identifies that exact public commit, and all 26 direct modules have live GitHub blob SHA equal to local immutable Git object. 24 native source SHA256 identical to upstream. Two actual native overlays differ and are independently resolved by public formal-port text edits (not theorem contradictions).

Canonical SU2 port: [formal upstream/port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/302c2f812075e1f0d94c76617b6085bc389e34b0/formal) immutable commit `302c2f812075e1f0d94c76617b6085bc389e34b0`. Author lane confirmed exact canonical provenance, then I fetched and verified the actual four live files at that commit:

- `formal/upstream.json`: blob `3362430128504b949021644d213461818bd65629`
- `formal/port.py`: blob `a8867bd070fde578cf8c6b104e941c57de68e827`
- `formal/edits/YM/CF/Thera/Sage.lean.json`: blob `13fab2d78f967dc5d5304c74f944342fe141b992`
- `formal/edits/YM/CF/Ione/Mesh.lean.json`: blob `e3af1411c31ae198818ec94c0217703718e81e14`

The public upstream pin also specifies Lean `leanprover/lean4:v4.32.0` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Assembly command from formal port: `python3 -I formal/port.py assemble UPSTREAM DIR` (clean pinned upstream checkout, fresh DIR). Source-only packet replay still needs the complete recursive imports/toolchain closure, not just these 26 direct modules. No Lean run or theorem claim is added by this note.

## 26 direct YM modules (exact upstream object, source SHA256 and actual native source SHA256)

| Path (relative to pinned upstream) | upstream Git blob | upstream SHA256 | actual native SHA256 |
|---|---|---|---|
| `YM/CF/Mew/Terms.lean` | `cc5efcc7ff14f3713592ad88546a3b528c774951` | `d1cc91a18c5d893af7279d267ac4e06410cefb420bb9fbc6217cf4c991e5e0b1` | identical |
| `YM/CF/Hype/Rome.lean` | `ba1540216207d28d4feff8360377454f02ce9988` | `f3f2f32745feec820ba2ee8688a1294ca0e6f14b9aad1a4d6f7f0526643aef49` | identical |
| `YM/Work/B06.lean` | `66005a02ad2996e80cd4a258e736956c63f5d537` | `92a8173f59d2591f25badd12b095a0807fa41c88ff73a629eb69612424ed2265` | identical |
| `YM/CF/Song/Agape.lean` | `fbeef460349cf9b2ab672c19a259bff8220e8b5a` | `673482d6d5e80a99e071b56c766669af8115e1c7167f2afdc2b1d32c77615bc8` | identical |
| `YM/CF/Thera/Sage.lean` | `cb34a0b2b681c15f6bed795fe9dc1de5424e38b4` | `e79070c6d7c3f2804c65703a082de09d048f4f9eb34b7244504c906cacee3576` | `49643d6118c58c49cebbd1bb14f710cdb0f74c5213f807e77a23a8844b49fd41` |
| `YM/CF/Song/Fish.lean` | `0f6afb047edbb23514baf198e8c81cbbf2f726c8` | `f7a27648b22bf481c5aa67663374ccb7dedec26a9e3879e16501e5b879b40e8a` | identical |
| `YM/CF/Vale/Wing.lean` | `d8892d33674e1d8eb000b24d41145cfe2ec972ab` | `eb7da89a4db91007fd9f8b87569b55c4f375ea6c51bfe7733a602ab2c6237b4f` | identical |
| `YM/CF/Py/Wall.lean` | `3ae13b90289a137c1edf9062f23d5209bc9ff9f1` | `1f35fa7972bc70981516e44fb44353c2710558b4af4077871c1dba5e826c782b` | identical |
| `YM/CF/Bloom/Apse.lean` | `cacc313926445b79d79a100cb819cfdbf62fca30` | `c116948a4e619dfd41cc44ccefb4a83dace77cc6ba2335bf8e3a19fe9772667f` | identical |
| `YM/Next/FLUCTUATIONS/Scales.lean` | `8d1d590f06551478d0bf4a9c9e5fb5dc2c3db3f0` | `ea9b9940857dcd286ac4edce85a70eea67e2009754335b9eb484bca08ec977ca` | identical |
| `YM/CF/Ione/Mesh.lean` | `69fda8918febcc8667dd57ed906c18f602f958e3` | `b239df1029d9bae9e6e79cf95b49157b9795f35d22c5cd266065b986b8cb7c87` | `7407862f91bc1734d4941dbfc8637ef52d547f0910f60ea7bc3fc653b3fd06f2` |
| `YM/CF/Mew/Rain.lean` | `b3f7760b94d958477d4308d950eb598e50879b3f` | `84c9ee78fcc0e0fcf76cc3057e46e9f67e0c8a3c807938e08562cdb35d8d50a1` | identical |
| `YM/CF/Hype/Flash.lean` | `e7151ce214a76d60123730f0b4fa7aca2ebd2cfb` | `bb34ccc0020e71cb2db0b12e97792f140964331bd944cec35b87381d99aa2891` | identical |
| `YM/ProjectorNext/PROJECTOR_EQUIVARIANCE/Links.lean` | `67930dfde463b1348ac3ae3183c8d50cf8e039f0` | `9b76881b6dd52c75e748db7762f02a5f0eb8cb2624dbfd008511d70ae5276457` | identical |
| `YM/CF/Vale/Basil.lean` | `5cbedf763af0d268f740925bc023bd4b6e1a783a` | `63d99bec3e9793049700717048863ee4886f9a0b0a7d94598129ba0b6d0ead72` | identical |
| `YM/Next/SCHEDULE/Clocks.lean` | `a13d841f36e6be4aa7a13032fc4df6f316a67344` | `86abae95005d8bad61f10be5ed0e79701a9808b448d044066dc7276e45831f43` | identical |
| `YM/CF/Vp929/Budget/Arith.lean` | `15e7e02ec02948df52eb4b75189fc289938a4ead` | `d0fce5392c8bf5472855b5645e856178b71352a80363dc71771ed77ce2d62d5a` | identical |
| `YM/CF/Hype/Tres.lean` | `6b3a443ada24aead16b6da1acc54d6f1e9530b72` | `099f527d353d91e357077fb7b5e85bed727f441cbd3f6f8b5c94863155afb38e` | identical |
| `YM/CF/Siete/Cloud.lean` | `49be72dcf748b57c863fbfd0b5e3ac9d71fdb8c8` | `3f1b4f2b1c869d3ac14bb17e835235b61cff285480bf3e5cd135323e002dacf6` | identical |
| `YM/Next/EXTRACTION/Tails.lean` | `62062b863fa78c1e209b3cbf2078febb4f807d50` | `4f43adcb2a06e14667d473de00b0221ee90d2b0e255931e9b5c1a32270fdd9b7` | identical |
| `YM/CF/Hype/Yom.lean` | `fd814af83f430c38c64c20bce54271e7fe06b2fe` | `4530a0419b2ffd86f3bd63632560f7c00120d90ab54b7fad6c98d0ef2da4cb77` | identical |
| `YM/ProjectorNext/PROJECTOR_EQUIVARIANCE/Trails.lean` | `d99983417fa8f6ac674ec28a81c1b68668072a52` | `986d9ccedea84041c7814aeb1d03850e00ca304f78ec1a8d6a3aacd32a154861` | identical |
| `YM/CF/Hype/Mora.lean` | `c1823dd8c3488d4e6de6d9f3aff1f4ea580d72a8` | `a0073085d52d5faeef4bb9fde16c73e5ac26e17ab4ccfed791ece8f0fa71c7a9` | identical |
| `YM/CF/Song/Tree.lean` | `3b120cff5c50c45f60210b07b7687ce98d47b68c` | `664c7eeebf23d301f1848e75fa2245d29ca044cd94838d179cb029c5adfb5be2` | identical |
| `YM/CF/Vp929/Analysis/Shooting.lean` | `9d2e8b5e467f8c0f2e25cd049586ef634a3d0220` | `be249023dd21860178d6282eec29d56f9ef3af0d160fe36a520c7cc8232c562e` | identical |
| `YM/CF/Vp929/Stage/Spine.lean` | `9da9bd81f9158fd89fc144f89b13ce641d94879d` | `706f20ae3974eea594e59305f04c031260f6537894b7295493bc99fc117a0a33` | identical |

## Two public patch overlays, independently reconstructed against immutable upstream

- `YM/CF/Thera/Sage.lean`: actual native SU2 diagonal hut uses +i/2, −i/2 (upstream SU5 values 4i/5, −i/5), public `formal/edits/YM/CF/Thera/Sage.lean.json` blob `13fab2d78f967dc5d5304c74f944342fe141b992`.
- `YM/CF/Ione/Mesh.lean`: actual native PressB constructor contains extra numeric witness, so post_C and scale_E preserve it via num.sub/wage and num.rsmul. Public `formal/edits/YM/CF/Ione/Mesh.lean.json` blob `e3af1411c31ae198818ec94c0217703718e81e14`.

I independently applied the exact JSON character edits using immutable upstream Git bytes and the public port.py algorithm, without executing downloaded content. Both upstream SHA256 and result SHA256 check, and reconstructed exact text equals actual local native source byte-for-byte:

```
YM/CF/Thera/Sage.lean upstream True patched True native byte-identical True patched blob 12fa35431dcdfd8ad92e2363a71a968057a215de
YM/CF/Ione/Mesh.lean upstream True patched True native byte-identical True patched blob 7dd624b1c72d79f0da9c345a36299e9cdb4b3003
```

No need to redistribute full upstream source or raw diffs: public edit artifacts are sufficient, with exact hashes, and upstream source licensing is respected. The previous 26-direct-module mapping gap is resolved. This supplements but does not mutate the original audit or #2917 archives.
