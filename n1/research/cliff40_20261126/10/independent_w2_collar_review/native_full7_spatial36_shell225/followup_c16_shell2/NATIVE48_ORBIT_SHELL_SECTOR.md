# Verified no-added-weight multi-vertex shell sector with certified accumulation

Model: native 48→16 signed fixed-tag row0, B pinned +e0, original exterior 79 source edges. First integrate all 1,504 genuine C1 even spins analytically with true odd-neighbor fields. Freeze all other retained exterior, and all nonreleased exterior odd variables, exactly +e0. This is an original conditional of the true dependency hypergraph, not a conjectured decomposition of the unfrozen orbit.

## Exact 16-color rule and physically compatible packed sector

With all original 3,136 odd C1-neighbor variables (928 V adjacent B, 2,208 Wfar) and 1,504 eight-neighbor C1 factors, assign each V vertex v color:
  (v_0 mod2,v_1 mod2,v_2 mod2,v_3 mod2,Σ floor(v_i/2) mod2).
Eight odd parity vectors times two parity-of-half choices produce 16 colors. Two distinct odd vertices sharing a C1 neighbor differ by ±e_i±e_j or ±2e_i modulo16. In the first case coordinate parity differs; in the second the parity of the half-coordinate sum flips (including wrap). Exact graph checker verifies every C1 factor has no duplicate color among its V incidence. This is a legal conditional block chromatic decomposition, not a claim that several separately released colors can be added when their mutual neighbors are integrated.

Choose the already proved true connected pair q_A=(4,5,5,5), q_B=(5,5,4,5), one shared C1 neighbor. Greedily pack other V singleton odds by decreasing actual responding source-edge count, then ascending actual C1 factor count and lex coordinates; admit a node only when its unchanged exact C1 neighbor-factor set disjoint from all prior released blocks. Checker exhaustively asserts maximality (does not claim maximum size), and verifies actual disjoint factor supports including pair. This yields **188 disjoint singleton blocks plus the genuine 2-node block = 190 released V odd variables**, with 886 responding C1 factors. These respond to 44 distinct literal sources (24 in singleton buckets, 20 in connected pair); 35 other source terms remain in the exact unchanged frozen factor. All 79 enter every normalization. There are seven source-active singleton blocks; 181 others have provably zero local source derivatives, but generally nonzero log-partition and k changes. They cannot be ignored when later restoring the true outer law.

Exact factorization of this physical partial integration follows because all actually retained even C1 factors after elimination have dependency hyperedges. Once other odd variables are pinned, no factor is incident to different released blocks. Direct exponential edges to frozen retained variables are odd-site local. Product of all selected block integrals and remaining constants is therefore the exact common partial Z (not independent approximation or inferred conditional independence after unfreezing other variables). The pair factor is NOT split.

## Directed true Haar accumulation

For each singleton use exact normalized radial Haar quadrature with 124 Gauss–Chebyshev-II nodes, degree247. Actual induced scalar field entries, fixed +e0 and actual phase derivatives for each factor are emitted by exact graph script; direct odd spokes enter exp(k L(s)) separately. Degree24 polynomial for true F, degree48 for exp, preserves all true jet polynomials (max radial degree ≤7*24+48=216 on selected support). Absolute argument of exp ≤5 since each released singleton touches at least 3 C1 factors. Uniform tails relative to true positive factors <2e−14 in each raw coefficient (use factorial/geometric with exp(e) positive denominator ≥e^-5; exact check uses e^5<243). Apply exact six-jet convolution product majorant and common normalization; no extrapolation from evaluation nodes. Exact rotational reflection sets odd source jets to zero for all fixed-collinear branches. Pair block uses the previously verified 100×100×18 fully coupled directed Haar result and true paired fourth state, not product of separate releases. Sum normalized log derivatives only through the mathematically exact disjoint factorization. Accumulate log partition ratios by exact rational dyadic reduction and log atanh series interval. Prefix and individual tier proofs in receipt.

Directed results relative to all exterior odd pinned but all C1 already Haar:
- 188 true Haar singleton total mixed release change [2.8637806097,2.8637810663].
- genuine connected pair contribution [.1917675274,.1917687287] (includes its own previously strictly nonzero cross interaction).
- **total 190-odd mixed log release correction [3.0555481371,3.0555497950]**.
- corresponding Hessian release correction [3.9352538019,3.9352538164], k score correction [−298.4038072238,−298.4038072116], log partition ratio [−581.2031619805,−581.2031619803].
- offset with actual common staged all-pinned exterior yields partial model mixed [−59.8133866794,−59.8133850214], with all six normalized raw jets recorded.

Large exact released sector, but much of the orbital model including all other V and Wfar odd, deeper even spins and unfrozen B still missing; there is no implication for full T(B) or total sign. Signed correction itself is not universal across sectors. The useful next objective is a provable width / compatible multiple-pair block lift or full conditional transfer controlling omitted sectors, not simply summing release effects of intersecting colors.

## Replay on Mac

Prerequisites: actual signed hypergraph from NATIVE48_ORBIT_SHELL2_ODD_CROSS, exact pair radial raw/result and exact prior all-odd-pinned 1504 receipt. CPU only, no samples, no GPU/publish.

```sh
python3 native48_orbit_shell_sector.py > native48_orbit_shell_sector.json
python3 native48_orbit_shell_sector_nodes.py
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_sector.cpp -o /tmp/c16orbitshellsector
/usr/bin/time -l /tmp/c16orbitshellsector native48_orbit_shell_sector_radial.txt native48_orbit_shell_sector_input.txt > native48_orbit_shell_sector_raw.jsonl 2>native48_orbit_shell_sector_raw.log
python3 native48_orbit_shell_sector_exact.py > native48_orbit_shell_sector_exact.json
```
Directed complete 188-singleton numerical run 0.58 s wall (0.20 s user), max RSS 1,687,552 bytes, exact rational accumulation separate (~seconds).
