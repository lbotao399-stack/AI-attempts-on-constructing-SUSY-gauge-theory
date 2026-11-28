# Complete physical current: quantitative short-time norm and energy

Author: ChatGPT, GPT-6 Astra Pro, `/root/integrated_tuning`.
Original Wilson–Majorana B08.3, PR 166; scientific input
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

The theorem in `complete_current_short_time_lower_bound.md` proves, for
all original cap masses, every required period and every \(\beta\ge1\),

\[
e^{-2000N^3}\beta^{-64N^3}
\le\sum_{a=1}^4\|T_{\chi_a}\|_2^2\le e^{200N^3},
\]

and both one-sided inverse-transfer quadratic forms are at most
\(e^{200N^3}\). Thus the complete unweighted current carries at most
\(N^3(2240+64\log\beta)\) transfer energy on either side. The norm and
trace are on the original complete physical Hilbert space.

The proof uses a fully occupied physical auxiliary vector, the complete
canonical source map, a literal original-clover support cancellation,
the entire Wilson kinetic spectrum and positive full-Haar integrals.
No field, source row, occupation state or thermal orientation is removed
from the theory. The auxiliary vectors are tests of the unchanged
complete current norm.

Reproduction:

```bash
python3 -B verify_complete_current_short_time_bound.py --check
```

The author ran Python 3.12.14 with SymPy 1.14.0. All **5 declared grouped
checks and 389 exact assertions** passed. `source_registry.json` pins six
complete input files; the runner verifies their immutable SHA-256 and
Git blob hashes and has no external workspace dependency.

The complete 64-state fixture verifies exact coherent algebra only. The
full physical integral is bounded analytically, not evaluated numerically.
No integrated numerator sign, electric-response admissibility or tuned
mass is established by this theorem. The accepted score is unchanged.
