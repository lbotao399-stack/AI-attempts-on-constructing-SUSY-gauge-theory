# Full 32-spin native geometry, positive atomic control (not Haar conclusion)

The input generator pins the actual two 16-site diagonal rings at transverse y=5 and y=7, site 0=(4,6,5,3), k=1, and all other retained spins to +e0. It enumerates the native odd-neighbor union: 176 stars, exactly 96 unary, 64 horizontal and 16 cross-ring rungs. The six row-0 marked native links have three +1 and three -1 effective phases. All raw stars, signs, including frozen incident links, and orientations are materialized in the canonical replay text. No projected factors or cross links are dropped in this comparison.

The 48 unit quaternions are the F4 root directions: 8 axes, 24 signed two-axis diagonals, 16 signed four-axis diagonals (uniform mass). The squared coordinate moments equal the normalized S3 moments through total power 3 (true polynomial degree 7), all odd components vanish by sign symmetry. Exact degree-8 diagnostics: q0^8 =15/256 instead of 7/128; q0^4 q1^4 error 7/3840; four-coordinate squares error 1/1280. Thus this control is an alternative law, and neither the prior angular bound nor its sum .172 controls substituting these atomic nodes.

For each odd star generate coefficient jets in R[s,t]/(s^3,t^2), t=k−1, evaluating F(k sqrt(g)) through term n=36. Each cyclic step is W_r(H_A⊗H_B), with W_r the actual signed unary+rung diagonal and H_i the corresponding rail pair, and the program computes the closed trace. Factorized GEMMs never materialize the full pair operator; each derivative jet convolution is exact algebra before Float64 rounding. Per-step rescaling is common to all six jets, so cancels at final formation of (log Z)_{kss}. The proof that the F series coordinate g≤64 holds because each literal physical summand is a unit quaternion; omitted base tail is bounded by the first positive omitted |k|=1 term times a geometric series. No outward-rounded end-to-end arithmetic interval has been claimed. In the independent 8-node control a full dense Kronecker assembly agrees with the factorized response to <4e-12. Reflection forces theoretical first s derivative zero for these exact symmetric atomic rules, seen at <3e-17. Cross-validation is numerical, not evidence of convergence to Haar.

Observed 48-node mixed response −2.73343095491919, wall time ~2.59 s for cyclic contractions, explicit arrays 599887872 bytes. All five sizes (8,16,24,32,48), the dense cross check, value, log Z derivatives and measured wall time are in the receipt. The numerical sign at 48 nodes is a useful assembly/control target, but not an accepted native Haar sign. In particular the two-smallest rule values differ by >1.

Separate matrix timing only (single-thread Accelerate, ordinary double): far 1400 square/14.2 ms/47.0 MB, near scalar×far/22.4 ms/73.5 MB, mixed spin1 /60.2 ms/160.2 MB, spin1 square times rank-1400 panel/166.7 ms/331.2 MB. These are shape-only inputs, not matrices built from physical coefficients. Keeping all six near jet panels simultaneously costs about 203 MB for one six-jet panel stack in double (1400×(4×1938+2×5185)×8 bytes); input and output stacks double that. The 12 far factors can reuse two dense rank-1400 blocks for base and k derivative. The main outstanding cost is real Galerkin coefficient construction and directed interval error, not the dimensionally feasible final double GEMMs.

Replay:
```sh
python3 native48_ladder_discrete_input.py > native48_ladder_discrete_input.txt
python3 native48_ladder_cubature_gate.py
clang++ -w -std=c++17 -O3 -ffp-contract=off -framework Accelerate native48_ladder_discrete.cpp -o ./c16ladderdisc
for d in 8 16 24 32 48; do VECLIB_MAXIMUM_THREADS=1 ./c16ladderdisc $d < native48_ladder_discrete_input.txt; done
VECLIB_MAXIMUM_THREADS=1 ./c16ladderdisc 8 dense < native48_ladder_discrete_input.txt
clang++ -w -std=c++17 -O3 -framework Accelerate native48_ladder_shape_bench.cpp -o ./c16ladderbench
VECLIB_MAXIMUM_THREADS=1 ./c16ladderbench
```
