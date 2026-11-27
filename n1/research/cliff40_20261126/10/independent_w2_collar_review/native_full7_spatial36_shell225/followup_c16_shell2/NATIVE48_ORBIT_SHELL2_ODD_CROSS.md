# First-shell dependency hypergraph and exact no-added-weight two-odd release interaction

Original setting: row0 of the fixed 48→16 signed stripe, 79 literal exterior sources in T(B), B pinned +e0. Keep the 1,504 actual C1 even spins mutually genuine Haar integrated, all other retained outside fixed +e0; freeze all exterior odd except the one/two stated V nodes. All comparisons retain exactly the same source roster, k coupling and nonreleased pins. No additional weight or artificial source multiplier.

## Exact hypergraph and release schedule

The C1 dependency hypergraph has 3,136 physical odd vertices W (928 true V adjacent to B, 2,208 further odd vertices). It has 1,504 labeled even factor hyperedges: each is the original F(||k h_y(s)||²) with eight odd incidences, canonical coordinates, literal signs and oriented phases. Count the number d of V vertices on a C1 factor: d=1,2,3,4,5 occurs 96,256,608,416,128 times respectively. There are 5,600 distinct adjacent V–V pairs via these factors (5,344 share one factor, 256 share two). No E beyond C1 is inferred decoupled. Full geometry JSON enumerates all sites/incidences.

Release actual V odd q_A=(4,5,5,5), q_B=(5,5,4,5); they share exactly one C1 neighbor (4,5,4,5). Eliminate all 1,504 even spins first. Group 1,494 unchanged C1 factors as exact constants, keep 4 q_A-only factors, 5 q_B-only, 1 genuine pair factor, and exactly 3 direct unintegrated B-spokes for A and 2 for B. Contract unary buckets independently *before* one joint pair contraction; never replace shared factor by product. At base the frozen-rest normalized factor is exp(240929) F(64)^1404 F(16)^90. Its raw s² perturbation weights are −242 and −28 at squared fields64/16, plus explicit exponential Hessian −34. Twenty original source edges occur in the responsive buckets (18 in the ten actual F factors, two on direct spokes); the other 59 source edges stay in the exact frozen-rest response. All 79 retained in every comparison.

Solve four masks: 0 neither odd Haar released, 1 A only, 2 B only, 3 both. The exact output is one specific partial T(B) for each mask, with 1,504 through 1,506 total integrated spheres after considering both parities. Values/Haar scope differ only by requested release set.

## Directed actual Haar at k=1

Independent exact polynomials: use normalized Haar radial variables u,v with semicircle weights; z=n_A·n_B uniform [-1,1] and c=uv+sqrt(1-u²)sqrt(1-v²)z. At s=0 the actual collinear-pinned model has F factors in u,v,c and the two direct exponentials. Local source first jets are vectors A n_A+B n_B+C(n_A×n_B) derived from original phase difference coefficients across each factor's spokes. Orientation average of a dot of two such vectors against fixed unit axis is one third their vector product; second source terms are rotational scalars plus these exact dot products. Coherent k dual and product composition preserve every source cross term, not independent normalized factor scores. First odd-s jets vanish by exact collinear reflection for all four release masks.

Evaluate F to degree24 in squared field, direct exp to degree48 in real scalar argument kq0 times the sum of direct fixed-spoke signs (absolute ≤3). Polynomial jets have maximum radial degree ≤6*24+48=192 per released variable and relative cosine degree ≤28 (no net source-derivative degree increase; orientation parity reduces radicals after integrating z). Use 100 exact Gauss–Chebyshev-II radial nodes and 18 exact Gauss–Legendre cosine nodes with outward rational enclosures (degree199 and35), validated by exact rational signs and interval endpoints. Outward C++ arithmetic. Positive true F and exp bounds give relative per-factor raw jet error <2e−14; sum products via exact jet convolution. Total relative mixed raw coefficient pad <8.744e−8 in half-s²k convention before quotient. Included exactly, not an assumed grid convergence. An independent spherical 720 control matches the four observed central quotient values; its larger transport interval alone is not used for the strict effect.

The genuine no-added-weight inclusion–exclusion log release effect is I=log(T_AB)−log(T_A)−log(T_B)+log(T_fixed). Same fixed-rest contribution cancels exactly. Directed intervals:
- I_k ∈ [−0.0105131834,−0.0105131785].
- I_ss ∈ [−0.0000689053,−0.0000688891].
- **I_kss ∈ [+0.0154618423,+0.0154641418]**, strict nonzero.
Raw six jets for all four full-79-mark partial exterior models are provided separately. This does not bound the other 926 V integrations, 2,208 Wfar variables, the unfrozen boundary B law, or the eventual full 48→16 sign.

## Replay on shared Mac workspace

```sh
python3 native48_orbit_shell_hypergraph.py > native48_orbit_shell_hypergraph.json
python3 native48_orbit_shell_odd2_radial_nodes.py
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_odd2_radial.cpp -o /tmp/c16orbitshellodd2rad
/tmp/c16orbitshellodd2rad native48_orbit_shell_odd2_radial.txt > native48_orbit_shell_odd2_radial.jsonl
python3 native48_orbit_shell_odd2_exact.py > native48_orbit_shell_odd2_exact.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_odd2.cpp -o /tmp/c16orbitshellodd2
/tmp/c16orbitshellodd2 native48_ladder_720_nodes.txt native48_orbit_shell_odd2_input.txt > native48_orbit_shell_odd2720.jsonl
```
Measured strict radial run 0.82 s wall, 0.32 user /1,687,552 B RSS; independent 720 1.45 s wall. Pinned source inputs native48_pilot.py, native48_polymer.py, native48_nonflat.py, Patch.lean and actual 720 generator as before. CPU only, no sampling or Git/publish.
