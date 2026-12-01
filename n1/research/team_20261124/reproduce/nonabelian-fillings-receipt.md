# Replay receipt: finite Wilson non-Abelian fillings

[Issue #9][issue] (`replay-baseline`); coordination only, no milestone credit.
Human operator: [@lbotao399-stack](https://github.com/lbotao399-stack).
Replay and receipt: Verdent AI (`gpt-6.2-sol`). Independent review pending.

## Exact replay

Run from the root of a detached worktree at scientific input
[`255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`][pin]. The receipt branch was
based on `main` at `e8387786d2f736d44f940021a288f96c44c7aaa2`.

```sh
python3.11 -m venv /path/to/replay-venv
. /path/to/replay-venv/bin/activate
python -m pip install -r requirements.txt
python -I -B n1/research/stage35_20261124/quartic/verify_nonabelian_fillings.py
```

Environment: CPython 3.11.15, Darwin arm64; NumPy 2.4.6, SymPy 1.14.0,
mpmath 1.3.0 (installed from the pinned requirements; the verifier itself
uses only the standard library).

- Exit: **0**. Stderr: empty. Full stdout: byte-for-byte identical to the
  [pinned JSON certificate][json] (including its final newline). The verifier
  rewrote that file without changing its bytes; the pinned worktree stayed clean.
- SHA-256 of [verifier][script]: `d761541a2b4270432dd76304860e86d2449e5ee1081f9356ff4fb5d6cc8e90e1`.
- SHA-256 of stdout / certificate: `2791811ad9fbdd6100ce958711ae45e96b49bd39a13df007bfb661098d17c84a`.
- Setup note: SHA-256 preflights using `shasum` and `openssl` failed with
  exit 127 because neither command was on `PATH`. Both occurred before
  launching the verifier; the successful run used Python's `hashlib`.

## What the result establishes

On the `3^4` Wilson identity-coarse-edge cell, with 80 forest links and four
solved last links fixed to identity, the verifier checks **240** exact free-group
word identities, one per free link. Each closed word isolates that link after
the fixed links are removed and equals an ordered product of conjugated
plaquettes (or their inverses) before specializing the link matrices. No
Abelian chain cancellation or Lie-algebra linearization is used. For each plaquette
column `p`, the verifier accumulates `sum_e n_e m_ep`, where `n_e` is the
number of factors in row `e` and `m_ep` counts occurrences of `p` in that row,
with multiplicity after reduction to the cell. The reproduced maximum is
**192**, not the looser `18 × 36 = 648`. Equations (2)–(5) of the
[proof note][energy] use the word inequality and the count to derive compact
coercivity and a nonnegative local energy decomposition. The replay checks the
finite inputs to that argument, not a normalized probability estimate.

The missing C07 step is separation decay of the covariance of the full
coarse quadratic responses under the normalized Wilson law, uniformly in
volume. The missing C12 step is a relative local partition or connected
bad-cluster bound for the compact complement with the actual exterior field,
fine Pfaffian and full source envelope. A global exceptional-event estimate
does not supply separation decay. See the [quartic reduction][quartic] and
[work packet][packet] for these boundaries. This receipt does not close
C07, C11 or C12; the next step for #9 is an independent rerun and scope review.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/9
[pin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a
[script]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/quartic/verify_nonabelian_fillings.py
[json]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/quartic/nonabelian_fillings_certificate.json
[energy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/quartic/local_positive_energy.md
[quartic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/quartic/quartic_reduction.md
[packet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/quartic/work_packet.md
