# Validation of the local PR 303 checkpoint

The checkpoint is confined to a new subdirectory of Renko6626's existing Issue 300 packet. The parent commit is 8f245d4e26a0c61e61194fb3dd8045548a747ab8. Local checks on 3 December 2026 used Python 3.12.14, NumPy 2.3.5, SymPy 1.14.0 and Lean 4.19.0 (6caaee842e94). The formal and numerical checks below have different scopes from the physical and analytic proofs.

Run the following in this directory, with the pinned Lean executable on PATH. The eight new-module invocations below are individual commands; no network or donor project build is required.

```sh
python3 -I -B check_bridge.py
python3 -I -B verify_geometry.py
python3 -I -B hopping/check_hopping.py
python3 -I -B staircase/check_staircase.py
python3 -I -B check_gauge.py
lean -t0 -DwarningAsError=true FiniteRotation.lean
lean -t0 -DwarningAsError=true HoppingCut.lean
lean -t0 -DwarningAsError=true hopping/HaarShell.lean
```

* The bridge checker enumerated 1,152 dyadic orthogonal frames, the two index-three coincidence conditions and the mask's mean \(2/81\). It checked the angular quartic \(11/27\) and nodal reproduction through degree eight.
* The principal geometry checker verified chiral Clifford intertwining, the AP character and both incidence lattices. At \(d=4096\) the exact upper bound for the scaled cubic error was \(1847628740140688/104810746006828125<1/16\). The seven-edge occupancy fixture had 20 Haar/parity-compatible cases in the chosen range and unique minimum nine. The fixed compact supports were also checked through six triadic meshes.
* The second hopping checker reproduces the alternative spatial lift, the straight-chain spin and color calculation, private-link geometry and the fixed-support minima at \(k=1,3,9,27\).
* The staircase checker reproduced the areas \(18,30\), the axial Haar coefficient \(1/68719476736\), and the independent coarse coefficient \(1/16\). It also checked the \(234,252,270\) areas for the trace-free rows, signed leading coefficient \(-4^{-234}\) and remainder constants.
* The gauge checker evaluated six noncommuting rational SU(2) path disks and 75 exact two-level thermal gap inequalities. The all-arity trace estimate and signed-measure arguments are mathematical proofs.
* All three Lean modules finished with status zero at trust level zero and warnings promoted to errors. The 22 rotation-file theorem axiom outputs use at most propext, Classical.choice and Quot.sound. The general graph-distance theorem printed the same standard axioms. The sharp shell/edge and gluing theorem reports used at most propext and Quot.sound. [Full finite-rotation receipt](lean-receipt.txt)
* All four unchanged PR 303 checkers in the parent directory also passed: verify_rotation.py, verify_thermal.py, verify_physical_stencil.py and finite_certificate.py. The original physical-stencil run rebuilt the \(3^4\) AP/P Wilson matrix over \(\mathbb F_{65537}\), verifying 972 pivots, 96 inverse columns and 11,664 EOM entries.
* The source check compared the PR 268 revision used in the proofs, 754083e61b016004fcf2ecfa3fafdd1ecddb4b28, with 60051f903ef3031c005fed1e5e0ab4eabbeaa576. The latter adds six finite Ward, four-star, AP-collar and one-link notes. Every previously cited PR 268 file was byte-identical between those two heads. PR 303 and main remained at their declared pins on that check.

The new results comprise finite algebra and measured-source obstructions, controlled bounds for explicitly specified source classes, and a conditional reduction for the full interacting hierarchy. A critical-mass ensemble integral, the full tuned single-generator estimate and the D10 common-limit theorem have not been evaluated here.
