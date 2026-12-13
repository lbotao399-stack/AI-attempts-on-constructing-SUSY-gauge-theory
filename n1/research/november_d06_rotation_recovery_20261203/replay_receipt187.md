# R187 replay receipt

D06 Issue #300 / PR #303, Renko6626; original signed AP/P Wilson–Majorana.
Parent b8549ce12f35b496e53fb6f3646678a782c44a1b;
observed main d65fb0c241e1230ee64617846ee531ca4fd7ebfd;
frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2.
Upstream: R186 fe13aeee1fbfcd58ab8cedb4f403cb6df1e407fd;
R181 9ea1f74a22d42bda6cf06ace4915a0e1a309a6be;
R182 afb80615e3068bd4ae724567c36aab37df259349;
R183 e83936dcac93bb4d674bded108cf1790f2668197;
#528 finite gauge/Berezin + two intervals
626607a1cbf3dc60934ca61aba658e8ec6a4ce16 and
d50a387d31d5d97ee7acae78a7f1fea702ab5124.

- `python3 -I -B r187_packet/check_loop_match187.py` actually
  ran with exact rational quaternion arithmetic, exit 0:
  7,056 exact pair trace/dot, 432 quartic matching, 216 rooted
  divergence and 2,808 repeated/inverse contact coefficient
  assertions. Includes zero real quaternion parts, weak
  chart factors conjugated by rooted transports, both left and
  right face derivatives and actual cyclic derivative signs
  in repeated/inverse word factors. These check finite local
  identities, not physical integration or uniform dynamics.
- With Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
  and the existing mathlib toolchain, strict
  `lake env lean -t0 -DwarningAsError=true ABS/RootedLoopMatching187.lean`,
  final exit 0, seven declarations. Initial algebra rewrite
  needed product grouping, repaired and rerun. No sorryAx or
  custom axioms; standard propext, Classical.choice and Quot.sound
  only. Does not formalize signed limits, Gaussian comparators,
  or the true reflected transfer.
- Exact independent native proof review hashes in
  [independent review](independent_review187.md); two source,
  sign, scale and temporal scope checks.
- `python3 -I -B docs/maintenance/research_index.py` and
  `--check` run on the exact path inventory, seven scoped
  additions, scoped README append and regenerated INDEX.
  No G/grade/route change. Main through #540 is not a new
  D06 proof at the physical source scale.

## Later #541 corollary in the same round

Live main master pin f606c803ba774e185320e63950c5b250f40aff44,
actual all-period source e0e8de1200d4d29ab6c524701ae97ccd132639bb
and review 441693950967c135eda9edd39cdbfd4984249eca.
The seven original entries were prepared before this main update;
the final exact branch inventory counts **ten** new scope files.
Executed `python3 -I -B r187_packet/check_strict_subpole_seams187.py`,
exit 0: 17,160 exact ordered sharp-product identities,
1,548 normalized signed-envelope inequalities (allows negative
Pfaffian fixtures), and 6,448 exact winding-free seam factors.
Executed strict `lake env lean -t0 -DwarningAsError=true ABS/SharpGaugeSeam187.lean`
in the same Lean/mathlib compiler, exit 0: four additional
finite rational envelope/variation statements, normal axioms only,
no sorryAx. The physics input and actual determinant comparison are
written and separately reviewed, not implemented by these tests.
Regenerated and rechecked the INDEX with all ten additions.
