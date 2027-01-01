# Exact native target import graph replay supplement

This supplement preserves the exact graph referenced by `NATIVE-ORIGINAL-PORT-REPLAY-MAP-20270101.md` without changing that earlier frozen note or map hashes. The JSON consists only of import module names and directed dependency lists (6,381 module nodes, 14,446 directed edges). It does not include Lean source text or establish that any imports compile.

- `target-graph.json`: 726,117 bytes; SHA256 `9dc6a2cb31fc487cab818c66fd7f40b1014d770e5bb0c9edcba634a65f463672`.
- Deterministic gzip (`gzip.compress(data,compresslevel=9,mtime=0)`): 95,369 bytes; SHA256 `08e1c8847cc523b9906445b6475f08d5312a16400958c542535581e7137c2ebc`.
- Binary gzip and 3 lexical text-only base64 chunks have been independently decoded to those exact hashes. Archiving either representation is sufficient.

```sh
cat target-graph.json.gz.b64.*.txt | base64 -d > target-graph.json.gz  # if chunks archived
sha256sum target-graph.json.gz
gzip -dc target-graph.json.gz > target-graph.json
sha256sum target-graph.json
python3 make-native-original-port-crosswalk.py --author-port replay --git-dir port.git \
  --output native-original-port-crosswalk-20270101.tsv \
  --graph target-graph.json --graph-output native-original-port-target-graph-crosswalk-20270101.tsv
sha256sum native-original-port-target-graph-crosswalk-20270101.tsv
```

The last output must be `bb577d315e14de912186f3a0ac99aa77a777699f5b3ee124f33b0260b2f88e71`, the previously independently checked exact 6,256-path YM intersection. The 125 other graph nodes remain outside that YM-only path map. This is proof replay metadata only, not scientific or score credit.
