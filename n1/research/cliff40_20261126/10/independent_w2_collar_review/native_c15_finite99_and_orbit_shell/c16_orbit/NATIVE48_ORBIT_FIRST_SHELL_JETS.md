# Exact native exterior one-shell jets, coupled-source witness and actual staged Haar releases

Scope: original 48→16 fixed signed stripe row0 at k=1 and the true 480-site retained boundary B of frozen 32-spin A. Exterior normalization T(B) contains 32,592 original exterior odd stars E and all 79 remaining source edges, not the 6 retained in A. Fixed B in these numerical fixtures is the genuine collinear exterior B=+e0. Unspecified retained/odd degrees are frozen exactly as labeled below; no approximation to their full measure is presumed.

## Exact graph and staged integration rule

V = exterior odd stars touching B has 928 elements. The first beyond-halo even shell C1 adjacent to V has 1,504 sites. Fully releasing C1 requires **3,136** incident exterior odd stars W: every V star plus 2,208 others not adjacent to B. Those 3,136 stars in turn see 3,040 more distinct even sites outside B∪C1 (neither A nor C1). Exterior source roster splits exactly 46 on V, 24 on W\V and 9 on later E\W. Thus tracing 928 odd factors as if isolated omits 2,208 genuine couplings and 33 source marks.

A correct staged interface before integrating E uses the original odd variables explicitly. Conditional on every exterior odd quaternion and the retained exterior outside C1, C1 even quaternions integrate independently with F(||k h_y(s)||²), y∈C1. Each h_y(s) is original signed sum of all eight odd neighbors, phases follow orientation; no parked star is removed. Multiply by exp(k L_rest(s)) on the 248,704 remaining exterior edges. Six Taylor jets in (1,s,s²,k−1,s(k−1),s²(k−1)) form an exact function of exterior odd variables and B/C-rest. The next integration must still average over actual odd couplings and deeper retained geometry; product factorization holds only conditional on odd variables, not for T(B).

At real all-+e0 odd and retained remainder, complete C1 Haar integration retains 41 marked original edges inside 1,504 fields and 38 marked edges explicit. Exact base normalization exp(240932) F(64)^1410 F(16)^94. Common normalized raw six jets:
(1,0,[-28.6792686084,-28.6792686083],[250420.5591213385,250420.5591213386],0,[-7181909.914557201,-7181909.914557200]).
Mixed log is in [-62.8689348165,-62.8689348164], a staged conditional value.

Release additionally one actual V odd (4,5,5,5). It sees five true C1 integrated even fields and three fixed B neighbors; includes six original marked incident edges and affects 12 source marks across all responding factors. The remaining 1,499 integrated even factors are grouped exactly as F(64)^1409 F(16)^90 at base; keep all other exterior explicit terms, all 79 original marks. Interchange of Haar integrations is exact. Occurring one-odd integral was computed by positive exact-degree19 720 spherical rule with outward Bessel/explicit exp arithmetic and independently bounded Haar differentiated transport: reintroduce five even auxiliaries first, then the free odd is linear field with physical degree8. Full *partial* six jets and normalization in receipt. Releasing this one V-odd changes the mixed log strictly positively by [0.119870526,0.169993578] and the Hessian by [0.173457322,0.173791200]. New partial total mixed in [-62.749064290,-62.698941239]. Do not assume this sign for releasing many or all remaining odd degrees.

## Genuine two-C1-site independent exterior check; cross-layer source terms are nonzero

Alternate order: exact odd Haar eliminated first, then hold all retained except two actual C1 neighbors A=(3,5,5,5), C=(4,5,4,5) fixed +e0. They share one V odd (4,5,5,5) and one W\V exterior odd (3,5,4,5). Execute both retained integrals with all 14 actual incident odd F factors. Include all 20 marks in those factors, even marks on fixed exterior spokes (14 on V, 6 on W\V). One odd from each class truly couples the pair. Independently compute simultaneous source and both single-side source variations at the identical base partition. Common degree19 720 Haar spectral method bounds each relative raw normalized jet: conditional on actual odd auxiliaries each released even has field cap8 and at most three original marked incident neighbor terms, globally k score cap14*8. No assumption of independent spins or distinct denominator. Full source mixed log lies [-8.492563264,-8.409942530]. Subtracting the two side-only components leaves strict nonadditive cross source contribution **[0.756830576,0.886852804]** to ∂k∂s² log; the analogous Hessian cross is [0.308940481,0.309424537]. This is exactly twice the offdiagonal mixed source derivative at common marks s_V,s_W, not a difference of denominators and not a weighted independent-sheet approximation.

Include all 32,578 other exterior odd-star factors at frozen retained exterior and every other mark by exact counts: base product F(64)^30547 F(16)^2031 and exact aggregated g_ss weights −604,−50. This gives all six normalized exterior jets for the actual *two-free-even* partial T(B=+e0) in receipt (true odd sphere integration for all 32,592 stars), no claim that frozen retained remainder is the actual C measure. These two partial geometries release different variables and cannot be added as if they partition the same conditional distribution.

## Replay

Shared sealed Mac directory. Exact degree19 720 node/certificate and associated complex derivative constants from prior C16 720 work (native48_ladder_near720_global_Haar_jets.py and its existing fixture). CPU only.

```sh
python3 native48_orbit_shell_geometry.py > native48_orbit_shell_geometry.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_pair.cpp -o /tmp/c16orbitshellpair
/tmp/c16orbitshellpair native48_ladder_720_nodes.txt native48_orbit_shell_pair_input.txt > native48_orbit_shell_pair720.jsonl
python3 native48_orbit_shell_pair_Haar.py > native48_orbit_shell_pair_Haar.json
python3 native48_orbit_shell_conditional.py > native48_orbit_shell_conditional.json
python3 native48_orbit_shell_odd_geometry.py > native48_orbit_shell_odd_geometry.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_odd.cpp -o /tmp/c16orbitshellodd
/tmp/c16orbitshellodd native48_ladder_720_nodes.txt native48_orbit_shell_odd_input.txt > native48_orbit_shell_odd720.jsonl
python3 native48_orbit_shell_odd_Haar.py > native48_orbit_shell_odd_Haar.json
```
Selected two-even 720x720 CPU time 6.61 s. No sampling, GPU, production, publish. Full T(B) remains open; no sign of unfrozen native row0 or final projected 48→16 orbit inferred.
