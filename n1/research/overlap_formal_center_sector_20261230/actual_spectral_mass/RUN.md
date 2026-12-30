# Replay, provenance and technical review

[Claim, assumptions and limits](README.md) · [Pins](pins.json) · [Verifier](replay.py) · [Run output](replay.txt) · [Symbolic tests](check.py)

## Local scope

The task is `overlap-formal-center-sector-20261230`, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) under Renko6626, a finite `adjoint_overlap` supplier. [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) is the earlier D11 work. The project maintainer owns [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639). This work changes only `n1/research/overlap_formal_center_sector_20261230/actual_spectral_mass/` on `local/1655-spectral-mass`. The ZIP includes a Git bundle relative to the main basis, `RECEIPT.json` with the exact output commit, tree, lane tree and blob IDs, and `SHA256SUMS`. No donor text, dependencies or build products are repackaged.

| Input | Commit | Tree |
|---|---|---|
| [Main basis and direct parent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor D](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Owner head L](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8757e63716e14272c5301d99d98d2c37ea8e71e3/formal) | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| `actual_support_transport` | `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `4b3d7a17fd5ce55edce35cd0fb8b154d993f412f` |
| `actual_pf_client` | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| `pfaffian` | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | `107c3cb5267cb9b1d944ebf92c5cbbdc157573cf` |

Read-only checks on 2026-12-30 found #1655 and #907 open and #1639 at L. Main advanced from `373b9d492b2b61ca2f368438e932fe07c28f9c23` to `153494e14427f21ab7653e78b3577474f62b329a`, tree `d36e77ccf08b739cdf0c662b38ce90d3b49b07a0`. Among the thirteen pinned base inputs only coordination and the generated index changed. Main contained the first-wave suppliers. It had no `actual_pf_client`, `actual_support_transport` or `actual_spectral_mass` directory at that readback. Eventual integration belongs to the owner. L requests `python3 -I docs/maintenance/classify_research.py` after `python3 -I -B docs/maintenance/research_index.py`. No shared or remote files, owners, registry or grades changed here.

## Declaration boundaries

- The physical target is pinned by [spectral mass](../../overlap_adjoint_20261205/spectral_mass.md), [regulator lines 20–62](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md), [gauge weight lines 13–96](../../overlap_adjoint_20261205/gauge_weight.md), [chiral measure lines 136–149](../../overlap_adjoint_20261205/measure_and_chiral.md), [D11 anchors lines 4–52](../../overlap_d11_nonexact_center_flux_20261226/anchors.md) and [D11 sources lines 176–221](../../overlap_d11_nonexact_center_flux_20261226/sources.md). The separate [center index](../../overlap_adjoint_20261205/nonabelian_center_index.md) is not imported as a theorem.
- The frozen assembly supplies the actual SU(2) symmetric-square action. The 42 YM source files and three project metadata files checked here agree byte-for-byte between P and L. Five files differ from D, specifically `YM/CF/Lattice/Slow.lean` and `YM/CF/Matter/{Anomaly,Mass,Pair,Rep}.lean`. The D and L hashes for the initial 42 files are carried by the pinned `actual_pf_client` packet. The three additional files in `extra_ym` agree on D, P and L. Only P is the compilation target.
- Relative to `YM/CF/`, `Fock/Laplace.lean:34`, `Fock/Volume.lean:32` and `Fock/PfMinor.lean:52` supply the actual `pf`, `volume` and `pf_square`. The previous `Orientation`, `Wilson` and `LatticeClient` supply the mass-one sign, charge skewness and ordered expansion. `Pauli`, `Rotate`, `FieldBasis` and `FockTransport` supply the real basis, congruence and determinant. `Support`, `Integral` and `Coefficients` handle the corrected support cap and weighted continuity.
- `Lattice/Frame.lean:90,120` and `Lattice/Overlap.lean:14,52–58` supply `PlaqBound`, `band`, `polar_square`, `overlap` and `gw`. `Lattice/Anti.lean:67` gives `anticut`. `Lattice/Symbol.lean:110,147`, `Lattice/Frequencies.lean` and `Lattice/Bare.lean:73–89` give the nonzero four-seam frequencies, `scale_pos`, `inverseMode` and `periodic_K` used in the identity-link proof.

## Dependencies and commands

The two external packets below are immutable inputs. Their lane trees and SHA-256 values are in `pins.json`. Each Base64 text decodes with `base64 --decode`.

| Filename | Library ZIP | Library Base64 |
|---|---|---|
| `Issue1655-actual-pf-e3e62d0e2e.zip` | `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740` |
| `Issue1655-support-transport-cf6cf90452.zip` | `libfile_fde3_f-014acd4351a08191836c1264893f3f1e_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740` |

The first contains the pinned `dependencies/pfaffian.zip`. Use its `actual_pf_client/RUN.md` for the precise official toolchain digest, nine package checkouts, manifest verification and source-build bootstrap. The run here reused that local original YM graph. The original cache returned HTTP 403 in the earlier work. The proof uses official Lean 4.32.0 Linux `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, Python 3.12.14 and SymPy 1.14.0. This client targets the actual 4.32 interface only.

The original project assemblies used fresh destinations and authorized local checkouts of P, D and optionally L. The following assembly commands are for a fresh bootstrap. Retain the resulting project build paths.

```sh
python3 -I /tmp/frozen1655/formal/port.py assemble /tmp/donor1655 /tmp/assembled1655
python3 -I /tmp/formal/port.py assemble /tmp/donor1655 /tmp/new1655
```

These additional targets were built against the existing frozen graph.

```sh
cd /tmp/assembled1655
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH XDG_CACHE_HOME=/tmp/cache1655
LEAN_NUM_THREADS=2 lake build YM.CF.Fock.PfMinor > /tmp/sp-pfminor.log 2>&1
LEAN_NUM_THREADS=2 lake build YM.CF.Lattice.Bare > /tmp/sp-bare.log 2>&1
```

Both succeeded. Lake reported 3037 and 3047 jobs including existing dependencies. The log hashes were `435e898c20d4689f8ce9d9e4469e0813e3e1ddd9b31e91eb40c94d8e471d6e66` and `d49a29d95b4ea4585b6b983e946d825b879c769b274c9ed82ac68429e28961af` respectively. The original builds include upstream linter warnings. They are distinct from the client replay.

From a fresh directory containing byte-identical copies of this lane's `*.lean`, `*.py` and `pins.json`, the final offline run used the following invocation. Substitute the corresponding local paths. The four named options add comparisons to existing source checkouts.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
unset LEAN_PATH
python3 -I -B -u replay.py /tmp/assembled1655 /workspace/scratch/Issue1655-actual-pf-e3e62d0e2e.zip /workspace/scratch/Issue1655-support-transport-cf6cf90452.zip --base /workspace/spectral1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655 > /tmp/sp-verified.log 2>&1
```

The verifier replaces `LEAN_PATH` and compiles the three supplier modules, both sibling clients and all local modules in fresh temporary object storage using `lean -j1 -DwarningAsError=true`. It trusts the prebuilt Lean, package and original YM objects in the selected project and compares source and manifest hashes. It checks 168 and 146 sibling axiom reports, six original reports and all 161 theorems across the eighteen new modules. Each report admits only `propext`, `Classical.choice` and `Quot.sound`. It then runs `python3 -I -B check.py`. See [the complete replay](replay.txt) for results. Its SHA-256 is `446c8f9499e95af9289194919cd7aaaf4b0a0fe2ca61f252313bdbfb252f4a4c`. The common 16-module prefix and the symbolic test report were byte-identical to an earlier clean replay.

## Independent checks and review

The exact SymPy calculation at side two constructs the identity-link four-AP Fourier modes using the spin matrices. It checks $H^2=13I$ and computes eight paired $24\times24$ Pfaffians by ordered first-row recursion. With $a=(1+3/\sqrt{13})/2$ the result is $(a+(1-a)m^2)^{48}$ in 192 slots. The determinant has exponent 96. The script also checks 84 synthetic ordered spectra and one mixed complex case, with even kernel dimensions from 0 to 12 and even indices from $-6$ to $6$. Five adversarial tests challenge odd multiplicity, missing conjugate partners, violation of the overlap circle, orientation reversal and a principal-root choice at negative mass. The synthetic tests illustrate the algebra only.

Initial proofs failed when a diagonal adjoint simplification was unavailable, when conjugate injectivity was left to simplification, and when a rewrite failed through the slot abbreviation. Entrywise equalities, explicit conjugation and simplification after unfolding resolved these. Normality needed the separate $\Gamma D\Gamma$ identity and cancellation. The projected inverse alone did not establish full nullity zero. `full_left_inverse` uses both identities and the complementary projectors.

The operator is Renko6626. The requested session label is GPT-6.3-Astra. The attested runtime is GPT-6 Codex. This is same-family AI work and review. The lead authored the spectral reflection, original lattice and polynomial clients, bounds, integrated partition and witness theorems, sector corollaries and verifier. The `blocking` collaborator authored `Diagonal`, `Kramers`, `Free` and `TraceIndex` and checked `Vacuum` and the exposition. This review clarified that the identity links supply one witness and that the stripped bound applies on the unit interval. The `audit1655` collaborator authored `Pair`, `Power` and `Counting` and separately checked the chiral, free, support, partition and witness proofs and the symbolic tests. The `registry` collaborator authored `Supported`, `Chiral` and `check.py` and separately checked the spectral, endpoint, trace, sector and replay interfaces. No human review, cross-family approval or status decision is claimed.

For an external label the next missing input is a sector-wide proof of the finite trace congruence and a supported witness attaining the predicted nullity. Until then use `leading_iff` with an explicit lower bound and witness or `untwisted_massless` for the zero face field. The zero face field proof gives no massless normalization for other labels.
