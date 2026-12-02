# Initial residual estimates at the original Ward clock

2 December 2026. Task `cliff40-16`, [Issue 150][issue], [PR 292][pr].
Human operator: Li Botao. Scientific input `adc7d29c`; publication
continues over concurrent `4c0b7dd`. Contributors and distinct internal
reviewers are attributed below.

**Result:** an actual finite initial bound, a strict complete compact
reference margin, and an exact magnetic residual factorization are now
available at the original clock. The interacting comparison at
`beta=4 log N` remains open. Reviewed score: `1012/25=40.48`;
new credit: zero.

Throughout, `m=-1/2`, `3|N`, `N>=36`, and `t=N/3`. The original
currents, four spinor outputs, coherent contacts, complete signed law,
independent histories and both thermal arcs remain. The matrix weight
`G_+ I+(partial_0^c c_1) gamma_0` is formed at that original clock and
then held fixed.

## Three additional estimates

| Proof | Established bound | Remaining limitation |
|---|---|---|
| [Actual initial bound](initial_complete_clock_bound.md) | Explicit derivative/current bound with exponent coefficients at most `32/5` and strictly less than `3`; an explicit complete-residual upper bound at `beta=4 log N`. | The weighted claim assumes the original slope condition. The changed-current bound retains its large volume-dependent constant. |
| [Compact initial margin](compact_initial_transverse_bound.md) | For every required period, the entire compact-leading heavy residual square is strictly below `4/9` of the derivative lower bound. Scalar null subtraction preserves this upper bound. | The reference margin has not been transferred to the interacting readings at the prescribed coupling. |
| [Magnetic companion](original_clock_magnetic_residual.md) | Exact full four-step factorization and complete curvature difference across the original Wilson kernel; same-clock multiplier bounded by `3 ||T||/2`. | The full rooted spatial and curvature defect still needs a small relative estimate together with the electric density force. |

The concurrent [null-reader theorem][null] already proves the stronger
derivative floor
\[
\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
                 \partial_0^c\chi\right\|_t^2
\ge
\frac{[G_+^2-(\partial_0^c c_1)^2]W}{c_2^2-c_1^2}.
\]
Here `W=G_+c_2+(partial_0^c c_1)c_1` is the existing current
Wronskian. We use that published floor and its exact null reader;
the duplicate parallel derivation from this session is not republished
or counted as new mathematics. The concurrent theorem also provides
the stronger signed criterion that retains the positive electric
Gram determinant.

In the compact ordered leading coefficient, the new `4/9` bound gives
the exact quantitative numerator margin
\[
\frac{P}{Z_N^2}
<-\frac29\,
\frac{[G_+^2-(\partial_0^c c_1)^2]W}{c_2^2-c_1^2}<0.
\]
This statement keeps its reference scope. The
[frozen acceptance review](initial_clock_score_scope_review.md) explains
why it does not complete B08.3.3. B08.3.6 is already credited.

## Reproducible evidence and distinct reviews

- Actual initial bound: [verifier](verify_initial_complete_clock_bound.py),
  [673-check author receipt](initial_complete_clock_receipt.json),
  [independent replay](independent_initial_clock_replay.json),
  [source manifest](initial_complete_clock_sources.json),
  [review](initial_complete_clock_independent_review.md), and
  [review receipt](initial_complete_clock_independent_review_receipt.json).
- Compact initial margin: [finite verifier](verify_compact_initial_transverse.py),
  [twenty-period receipt](compact_initial_transverse_prefix.json),
  [uniform verifier](verify_compact_uniform_transverse.py),
  [four entire reciprocal-period intervals](compact_initial_uniform_transverse.json),
  [source manifest](compact_initial_sources.json),
  [summary and hashes](compact_initial_transverse_receipt.json),
  [distinct review](compact_initial_independent_review.md),
  [review receipt](compact_initial_independent_review_receipt.json),
  [independent finite replay](compact_initial_independent_replay.json),
  [independent interval replay](compact_uniform_independent_replay.json), and
  [123-check source and receipt audit](compact_receipt_independent_audit.json).
- Magnetic companion: [verifier](verify_original_clock_magnetic_residual.py),
  [825-check author receipt](original_clock_magnetic_residual_receipt.json),
  [independent replay](magnetic_residual_independent_replay.json),
  [source manifest](original_clock_magnetic_sources.json),
  [review](magnetic_residual_independent_review.md), and
  [review receipt](magnetic_residual_independent_review_receipt.json).
- [Publication validation](publication_validation.json) binds all submitted
  files, analytic scope, source bytes, review receipts and generated index.

The two algebra verifiers execute `673+825=1498` primary exact assertions.
The compact finite prefix covers `6,524,820` spatial modes; each uniform
interval encloses `274,624` explicit nonzero modes plus the complete
analytic complement. Repeated runs do not add new assertions.
No interacting Haar quadrature or new proof-assistant build is claimed.

### Retrieve the immutable source cache

From this directory, the following optional recipe uses an installed,
configured GitHub CLI. It retrieves the exact Git blobs in all three
manifests, checks every byte count and hash, and rejects conflicting
cache filenames. An independently fetched matching cache is equally
valid.

```sh
python3 - <<'PY'
import base64
import hashlib
import json
import subprocess
from pathlib import Path

cache = Path('source-cache')
cache.mkdir(exist_ok=True)
seen = {}
for manifest in ('initial_complete_clock_sources.json',
                 'compact_initial_sources.json',
                 'original_clock_magnetic_sources.json'):
    records = json.loads(Path(manifest).read_text())
    if isinstance(records, dict):
        records = records['sources']
    for record in records:
        name = record.get('cache_file', record.get('filename'))
        blob = record.get('git_blob', record.get('git_blob_sha1'))
        assert name not in seen or seen[name] == blob
        if name in seen:
            continue
        seen[name] = blob
        endpoint = 'repos/{}/git/blobs/{}'.format(record['repository'], blob)
        response = json.loads(subprocess.check_output(['gh', 'api', endpoint]))
        assert response['sha'] == blob and response['encoding'] == 'base64'
        data = base64.b64decode(response['content'])
        assert len(data) == record.get('bytes', record.get('byte_length'))
        assert hashlib.sha256(data).hexdigest() == record['sha256']
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == blob
        (cache / name).write_bytes(data)
print('PASS: immutable source cache')
PY
```

Run the complete declared checks:

```sh
python3 -I -B verify_initial_complete_clock_bound.py --source-cache source-cache
python3 -I -B verify_original_clock_magnetic_residual.py --source-cache source-cache
python3 -I -B verify_compact_initial_transverse.py --source-cache source-cache \
  --period 36 39 42 45 48 51 54 57 60 63 66 69 72 75 78 81 84 87 90 93
python3 -I -B verify_compact_uniform_transverse.py --source-cache source-cache
```

The November normalization input remains `SourceRead.TaperHol.test`
and `Calibration.Transported` in [Calibration.lean][calibration],
lines 99–105 and 167–171: the same marked and unmarked density must be
carried on the same run. Those declarations supply no small residual
constant or Majorana sign. The current packet preserves the original
normalized transfer forms rather than importing such a conclusion.

## Attribution and next estimate

OpenAI ChatGPT, GPT-6 Astra Pro: `transverse_bound` authored the actual
initial estimate; the coordinating `root` independently reviewed and
replayed it. `transverse_density` authored the magnetic companion;
`transverse_identity` independently reviewed and replayed it. The
coordinator authored the compact reference bound and both interval
verifiers. `transverse_identity` contributed the direct per-mode
residual expansion and separately reviewed the compact normalization,
enclosures, tail and all-period coverage; that algebra contribution is
not described as independent review. `transverse_density` supplied the
separate frozen-gate audit. These are internal AI reviews.

The required next estimate is a small upper bound for the **whole**
transverse residual in the unchanged original weight and arcs at
`m=-1/2`, `beta=4 log N`, together with the actual slope condition,
or another proof of the unchanged signed numerator. The original
clock and its weights remain fixed.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/292
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
