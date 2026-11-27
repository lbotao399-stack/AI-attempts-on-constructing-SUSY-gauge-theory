# Original N6 all-time AP replay, portable fixture for #160
Use Python 3.10+ with NumPy/SciPy; this is one local CPU factor/solve, no network, new chain, or reweight. Replay only a pre-existing recovered field. Start:

    python -B replay.py \
      --geometry-helper PATH/e07_d4_fixture.py \
      --original-ward PATH/upstream/ward_sample.py \
      --runtime-dir PATH/patched_runtime \
      --archive PATH/ward-a8-first.rows.gz \
      --field PATH/start-700050.npy \
      --previous-receipt PATH/near_zero_one_source/receipt.json \
      > receipt.json

The launcher pins 2-thread library caps and a hard wall timeout of 50 s. It exits nonzero on mismatch or timeout; treat stdout as a receipt only if exit 0. The checker verifies every input's SHA256 before executing the exact verified runtime/helper bytes; it ignores pycache, and does not execute the archived original Ward module or the geometry helper's translate demonstration.

Acquire/verify inputs independently:
* Geometry helper is the existing #160 e07_d4_fixture/e07_d4_fixture.py, exact pinned bytes SHA256 starting 0b2886d3.
* Upstream original Ward sources are #53 9862aa2a5fe6493ebf35960501100dab6570dc5f (ward_sample.py Git blob 6ba66af49d6d1b7c92b030c2ca137bc2cb092a71). Keep the untouched ward_sample.py for the --original-ward identity.
* The --runtime-dir holds ward_sample.py from applying #160's E07_D4_CAPTURE.patch against the exact original (patch SHA256 3383d842f6c8164100fb4846cdb19da7e32d1b0b102ab84b3bbae084efe61431), plus untouched upstream hermitian.py and wilson_gauge.py. No other modules need be executed. Exact SHA256 keys are in PINS in check.py.
* ward-a8-first.rows.gz is the original #53 archive Git blob 84517fb0f2bbee85448c02a056afdde503800a7b (SHA256 d9eabbd0…). Obtain the blob bytes, not the JSON/base64 wrapper; receipt records one CRC-verified unique anchor row.
* start-700050.npy is the separately recovered field from the near-zero archive replay (NPY SHA256 86409fba…, link bytes SHA256 f4dfe913…). Obtain the exact existing recovery output; it is NOT embedded in the archive JSONL. If unavailable, acquire it from that replay's publisher rather than silently regenerating a different field. This checker never reconstructs the initialization sweeps.
* The existing #160 near-zero one-source capture artifact supplies near_zero_one_source/receipt.json (SHA256 ad1bd19d…). No network retrieval is done by the checker itself.

Fixed inputs, row pins, mass −1/5184, original source [0] and test signs are stable. Timestamps, runtime, last-bit floating outputs and receipt SHA may vary by BLAS platform; use the checked tolerances and PASS/exit code for a fresh replay. Both the actual archived center marks and the earlier single-source sidecar anchor are checked anew. All six native AP time cuts compare to independent eight-direction CW8. The correct seam-sensitive summation by parts closes to tolerance; wrong periodic wrap must fail materially. This is finite engineering geometry, not evidence of a physically supported source family or E07 continuum convergence.

