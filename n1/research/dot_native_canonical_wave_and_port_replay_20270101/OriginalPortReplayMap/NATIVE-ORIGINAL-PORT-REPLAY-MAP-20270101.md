# Exact native original YM source replay map (2027-01-01)

This is provenance metadata for replay, not new mathematical proof or a score change. The upstream source text is not redistributed here.

## Immutable public assembly

- Own port repository: `https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory` commit `302c2f812075e1f0d94c76617b6085bc389e34b0` (`work/referee-ready-20261229` at restoration).
- Its `formal/upstream.json` SHA256 `b4b48cf80cd5a8733a431c4c7e62391b80047e8546a6b28912d7cb7ef9aae678` pins upstream `https://github.com/yang-mills-group/OpenAI-chiral-20261115` commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`, Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
- `formal/port.py` exact SHA256 `cf9f7c35e5364416335de2c72081c7bde291e1bdb74db76d2ca2c098225a4344` assembles clean upstream plus `removed`, `adapted`, `unused.txt`, `overlay/` and `edits/` from the same own commit. A path in the map is an exact module path, never a basename match.

Reproduce the source tree and full map (run from a clean directory; public pinned source access required):

```sh
git clone --bare https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory.git port.git
mkdir replay
git --git-dir=port.git archive 302c2f812075e1f0d94c76617b6085bc389e34b0 formal | tar -x -C replay
git clone https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout --detach 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -I replay/formal/port.py assemble upstream replay/project
python3 make-native-original-port-crosswalk.py --author-port replay --git-dir port.git \
  --output native-original-port-crosswalk-20270101.tsv
sha256sum native-original-port-crosswalk-20270101.tsv
```

The generator checks public Git blob hashes for every present local recipe and verifies both edit result SHA256 and overlays with no upstream slices. It records only local content hashes for upstream all-copy source, overlays with upstream slices, and imports-only stubs; these are not asserted independently retrieved from upstream in this audit. Exact local `formal/port.py` itself checks upstream text digest and final result digest when assembling edits. The original upstream repository has no redistribution license; see the exact own `formal/README.md`.

## Observed native source metadata

| Class | All YM | Native target graph YM |
|---|---:|---:|
| Edited result verified | 521 | 179 |
| Full overlay copy verified | 37 | 29 |
| Upstream copy, local digest only | 11,392 | 6,016 |
| Overlay with upstream slices, local digest only | 7 | 2 |
| Imports-only stub, local digest only | 202 | 30 |
| Total | 12,159 | 6,256 |

Zero mismatches among the checked edit/full-overlay results. The exact 26 direct imports in audit #2917 had 24 upstream source matches independently checked by B7; the two port-edited results are exact public edit recipes `formal/edits/YM/CF/Thera/Sage.lean.json` (Git blob `13fab2d78f967dc5d5304c74f944342fe141b992`, result `49643d6118c58c49cebbd1bb14f710cdb0f74c5213f807e77a23a8844b49fd41`) and `formal/edits/YM/CF/Ione/Mesh.lean.json` (blob `e3af1411c31ae198818ec94c0217703718e81e14`, result `7407862f91bc1734d4941dbfc8637ef52d547f0910f60ea7bc3fc653b3fd06f2`), both local results matching the public edited hashes.

Exact native target import graph has 6,381 nodes, of which 6,256 are YM source paths. Its JSON SHA256 is `9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672`. Pass `--graph target-graph.json --graph-output native-original-port-target-graph-crosswalk-20270101.tsv` to the same generator for the exact intersection. The other 125 graph nodes are not YM and are not covered by this map. This does not certify native object closure or complete imports.

## Archived map content and decoding

| File | Uncompressed SHA256 | gzip SHA256 | gzip bytes | Text chunks |
|---|---|---|---:|---:|
| `native-original-port-crosswalk-20270101.tsv` | `9bd38fda7f193c077fe5f344765ef5e1bfdec2aa3579ccf48754c87d10a95f9e` | `9d9ee095186cbc69ecb224d64182a351f0fe55ab6323faa562900b02c2399d85` | 634431 | 15 |
| `native-original-port-target-graph-crosswalk-20270101.tsv` | `bb577d315e14de912186f3a0ac99aa77a777699f5b3ee124f33b0260b2f88e71` | `93622c9576f7a1ca00717698122a5b1d8398a7cfb36fa43847578b5f3634ce4f` | 322300 | 8 |

Binary gzip artifacts and text-only split base64 alternatives encode identical gzip bytes. Where only the chunks are archived, reconstruct by exact lexical order:

```sh
cat native-original-port-crosswalk-20270101.gz.b64.*.txt | base64 -d > native-original-port-crosswalk-20270101.tsv.gz
cat native-original-port-target-graph-crosswalk-20270101.gz.b64.*.txt | base64 -d > native-original-port-target-graph-crosswalk-20270101.tsv.gz
gzip -dc native-original-port-crosswalk-20270101.tsv.gz > native-original-port-crosswalk-20270101.tsv
gzip -dc native-original-port-target-graph-crosswalk-20270101.tsv.gz > native-original-port-target-graph-crosswalk-20270101.tsv
sha256sum native-original-port*crosswalk-20270101.tsv*
```

The map contains only path, native content SHA256, provenance class, public recipe path/Git blob when applicable, and expected edited/full-overlay result SHA256. It is not a copy of the unlicensed upstream proof.
