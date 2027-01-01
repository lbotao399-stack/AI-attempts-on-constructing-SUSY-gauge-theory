# Independent readback: packet55 original-port source replay map

Scope: read-only provenance audit; no Lean compilation, no theorem or score claim. Immutable public source refs: `yang-mills-group/OpenAI-chiral-20261115` commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`; SU2 port `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory` commit `302c2f812075e1f0d94c76617b6085bc389e34b0`, `formal/upstream.json` Git blob `3362430128504b949021644d213461818bd65629`, SHA256 `b4b48cf80cd5a8733a431c4c7e62391b80047e8546a6b28912d7cb7ef9aae678`, `formal/port.py` Git blob `a8867bd070fde578cf8c6b104e941c57de68e827`, SHA256 `cf9f7c35e5364416335de2c72081c7bde291e1bdb74db76d2ca2c098225a4344`. Live public connector previously verified these commit-pinned file blobs and all 26 exact #2917 upstream YM files; no new live network retrieval of each of the 12,159 files.

Decoded all 23 table chunks in memory (15 full-map, 8 graph-map), SHA256 matched every chunk manifest. Exact gzip 634431 bytes SHA256 `9d9ee095186cbc69ecb224d64182a351f0fe55ab6323faa562900b02c2399d85`, raw TSV SHA256 `9bd38fda7f193c077fe5f344765ef5e1bfdec2aa3579ccf48754c87d10a95f9e`. Exact graph map gzip 322300 bytes SHA256 `93622c9576f7a1ca00717698122a5b1d8398a7cfb36fa43847578b5f3634ce4f`, raw TSV SHA256 `bb577d315e14de912186f3a0ac99aa77a777699f5b3ee124f33b0260b2f88e71`.

Both TSV counts and all five provenance classes match README. All 12,159 unique module paths exactly equal assembled local project/YM source paths; every native_local_sha256 matches actual source bytes. All 6,256 graph map rows exactly equal the corresponding master table row. No source bodies distributed in metadata.

Stronger independent local immutable Git readback:
- 11,392 copy modules: native source Git blob equals exact upstream tree blob.
- 521 edit recipes: exact local immutable port recipe blob; exact upstream Git blob and input SHA256; independently apply literal JSON edits in memory, resulting exact bytes match native source and expected SHA256.
- 37 full overlay recipes: exact immutable port recipe blob and source bytes.
- 7 upstream-slice overlays: exact immutable port recipe blob, exact source upstream Git blob where present, independently reconstruct upstream slices in memory, exact native bytes.
- 202 imports-only stubs: exact immutable unused.txt blob and module membership, upstream Git blob and exact import-only extraction.
All 12,159 checked; zero mismatches. This confirms immutable **local** source reconstitution, not a fresh retrieval of every public path. Conservative README labels for upstream-copy/slices/imports-only local digest remain warranted.

Graph supplement decoded three chunks in memory; every manifest SHA256 exact, gzip SHA256 `08e1c8847cc523b9906445b6475f08d5312a16400958c542535581e7137c2ebc`, raw JSON SHA256 `9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672`, byte-identical actual local target-graph.json. Exact 6381 nodes, 6256 YM nodes match subset keys. Other 125 not covered by YM map. To externally reconstruct graph input: `cat target-graph.json.gz.b64.*.txt | base64 -d | gzip -dc > target-graph.json`. No recursive object closure or proof claim is inferred.
