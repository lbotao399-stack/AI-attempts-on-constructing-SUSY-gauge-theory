# Four complete native colors and first genuine three-vertex lift

Use same true 48→16 fixed-tag signed stripe and entire actual exterior 79 source directions, k=1,s=0. B and exterior outside the stated released set remain +e0; all 1,504 even C1 variables are always Haar integrated before releasing exterior odd vertices. No added weights, non-native factors, or extrapolation to full exterior law.

## Actual completed 224-odd plan

The prior two complete colors contain 128 genuine V odd vertices (48 coupled pairs +32 singleton components). Matching-compatible exact maximal closure of these colors includes two more 48-node complete classes (0,1,0,0;0 and 1). The exact dependency checker verifies all 96 new odd vertices are singleton components disconnected both from each other and all old components. 352 genuine additional C1 factors, 12 newly responsive source marks; old responsive count30; 37 exterior sources still on fixed-only factors. All 79 remain in common physical response. Thus exactly 224 odd Haar released plus 1,504 C1 even; the existing 48 real pair terms are not factorized.

The numerical singleton backend uses actual 124-node normalized radial Haar rule with outward rational nodes/values and degree24 F, degree48 direct exp, same analytic raw Taylor remainder and phase orientation as prior exact sector. Per fixed source block positively normalized; effects are added only after graph-disjoint-factor proof. It actually computed all 96, 0.60 s wall/0.09 s user/1,671,168 B max RSS. Exact accumulation and full exterior fixed-rest normalizer integrated separately.

Directed results:
- both new complete classes *after old two* mixed increment [0.9431182336,0.9431183335], Hessian [1.1828964815,1.1828964834], k [−146.5499384358,−146.5499384332].
- full 224 vs all V pinned (C1 still Haar): mixed [3.0060724277,3.0061310242].
- actual partial full exterior mixed [−59.8628623888,−59.8628037922], all six normalized jets in exact receipt.

## Actual smallest next connected path with genuine phase response

Input graph validation: any further *complete* fifth color class on top of this fixed 224 has an induced connected component of at least 20 vertices (exhaustively check all 12 remaining classes; this is a component-size statement, not treewidth lower bound). In contrast there are exactly 32 possible **single** new V releases creating a connected three-vertex path by merging two old singleton leaves and leaving all other old components exactly untouched. Selected actual triple of maximum responsive mark count: add center R=(5,5,2,3) to previously free leaves L=(5,4,3,3), M=(5,6,3,3). Two genuine common C1 factors at (5,4,2,3), (5,6,2,3), separate, no triple factor. Fifteen physical local F factors: 4 private on L, 4 on M, 5 on R and one link each. Seven true source edges respond (four in leaf F fields, three leaf direct spokes); actual common factors and all center-only factors/direct spokes unmarked. Center alone cannot change any source derivative at the pinned-leaf fixture. No other old integrated component gets support change. This is a strict independent case of source interaction through an unmarked but physically coupled third node.

Conditioned on fixed center radial coordinate u and orientation n, each true leaf branch integrates separately over its own radial/relative-angle variables; no independent-leaf assumption without conditioning. The first-source vector J=A n_leaf+B n_center+C n_leaf×n_center after relative-angle azimuthal average becomes (A z+B) n_center. Its second-source trace component averages linearly; trace-free rank2 may be dropped after final angular average because at s² it multiplies only scalar zero-order factors. In forming center total keep the two first-order branches, so their shared center n produces a genuine 2/3 cross product in the averaged Hessian. Use common k dual arithmetic. Integrate center last. Degree caps before Haar moments: radial ≤240 (124-node rule exact degree247) and each relative angle ≤28 (18 nodes, degree35). Each raw factor has relative analytic Taylor error <2e−14, multiply via exact 18-factor jet arithmetic. Symmetry sets odd-s coefficients zero only after the appropriate integration.

At real k=1, center alone source correction exactly zero, but release it after both old leaves already Haar:
- mixed correction [−0.0009952890,−0.0009889519], strictly negative.
- Hessian correction [0.0017392490,0.0017392764], k correction [−1.6890714579,−1.6890714570].
- new 225-odd partial exterior mixed [−59.8638576778,−59.8637927441].
Numerical directed path integration 1.11s wall/0.70s user, 1,753,088 B RSS. No claim about complete fifth class or full exterior/48→16 sign.

## Replay, Mac-only

Prior sealed actual shell hypergraph and two-color raw/exact receipts, and registered 124 radial/18 angle nodes needed; their established notes provide generators. CPU only; no sampled data, Git/production/publish.

```sh
python3 native48_orbit_shell_fourcolor_ext.py > native48_orbit_shell_fourcolor_ext.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_fourcolor_ext.cpp -o /tmp/c16orbitshellfourcolor
/tmp/c16orbitshellfourcolor native48_orbit_shell_sector_radial.txt native48_orbit_shell_fourcolor_ext_input.txt > native48_orbit_shell_fourcolor_ext_raw.jsonl
python3 native48_orbit_shell_fourcolor_ext_exact.py > native48_orbit_shell_fourcolor_ext_exact.json
python3 native48_orbit_shell_threepath.py > native48_orbit_shell_threepath.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_threepath.cpp -o /tmp/c16orbitshellthreepath
/tmp/c16orbitshellthreepath native48_orbit_shell_twocolor_nodes.txt native48_orbit_shell_threepath_input.txt > native48_orbit_shell_threepath_raw.csv
python3 native48_orbit_shell_threepath_exact.py > native48_orbit_shell_threepath_exact.json
```
