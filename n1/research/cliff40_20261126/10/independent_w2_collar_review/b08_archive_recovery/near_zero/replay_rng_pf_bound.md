# Offline finite-history bound: replay contract

Run with Python and NumPy:
```sh
python replay_rng_pf_bound.py ward-a8-first.rows.gz expanded_with_two_rows.json
```
The CLI reads exactly two pinned inputs, verifies archive SHA and all line CRCs, verifies geometry SHA, and writes JSON to stdout only. Recovered geometry is a finite numerical trace, not independent original field custody. A deliberate geometry/byte mismatch must fail.

Pinned source copies (SHA-256):
- markov.py 5b70cee3e99be983ebc1793683accf4db98872d710723442e2e2643b67d23134, lines 18–24 (seed, hot, beta), 42–47 (initialization and Wilson warmups), 66–85 (transition structure, candidate measurement, exactly one outer uniform and accounting), 85–105 (end-of-batch log measurement and reset).
- wilson_gauge.py fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e, lines 29–35 (cold skips normal draws, hot samples shape V×4×4); 77–101 (one permutation of eight parity/direction buckets; subset uniform draws *only* when fraction <1; draws shaped as realized subset count, including zero-sized no-ops; one normal vector and one internal Metropolis uniform per selected site; no draws conditional on geometry or acceptance). Candidate-measurement calls themselves are deterministic; see ward_sample.py 92–133, SHA 888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d.
- Replay environment verified Python 3.10.9 / NumPy 2.2.6 / PCG64. Original archived sampler runtime NumPy release not established here. All reproduced endpoint log lower inequalities are consistency checks, not bitwise RNG identification. The claim is conditional on matching draw stream.

For each completed block with k acceptances, write a_i=-log(u_i) and its preceding recorded base log weight L. Every ideal-MH retained base log weight in that block is >= L - sum of k largest a_i. Rejection leaves the weight unchanged; using the largest k bounds any prefix since all a_i are nonnegative. The raw charge-normalized negative-target Wilson Pf has cap ( (4+m)^2+4 )^(12*6^4/4) by disjoint-neighbor row norms, Hadamard and the parity-Schur determinant identity (ward_sample.py 23–64, 104–127). This bounds the *absolute* target Pf, not its sign or insertion marks. Combining gives a per-block target-to-base absolute weight cap. Unknown geometry or weight remains unresolved; no reuse of the endpoint as all 32 rows.

All displayed decimal results are floating approximations to the conditional inequalities, not outward-rounded certificates. An exact physical reading also requires validated roundoff for the logged base Pf and acceptance comparison. E.g. if the ideal accepted comparison has certified additive slack e and checkpoint log enclosure radius h, use lower L-h-sum_top_k(a)-k*e (and account for rounding/log evaluation); use certified endpoint enclosures for known weights and outward arithmetic for sums. No such interval error audit is in this package. No claims for bounded-W chains, future/holdout histories, signed cancellation or Ward determinant.
