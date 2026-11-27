# Three independently replayed research steps

- B08: `CURVATURE_ORIENTATION.md` and `ward_curvature_cells.py` give a
  finite-operator sufficient singular-value condition independent of
  lattice side, `ε<(-2m−m²)/30` where ε is a uniform plaquette defect
  and −1<m<0. A fixed-mass curvature-controlled homotopy to a flat
  reference supplies sign on a connected section. It gives no oriented
  deformation of an arbitrary field from an endpoint defect alone, no
  probability of the section in the Wilson measure, and no B08 sign
  bracket. Replayed 16 exact noncommuting AP Fourier cells with SymPy.
- C15: `python -W error -B -m unittest -q test_outside_adjacency test_two_site_outside_cut test_common_zero_score`
  under `c15_native_bond_fixture` (Python+mpmath, 4 tests). The outside
  graph preflight gives 136351 constant identity edges (and 25650 unary /
  100143 pair dependency candidates, not a lower bound on treewidth).
  For the one-edge cut all exterior parameters are zero; it demonstrates
  real nonseparability when that edge is live. Independently, for a
  **common** incoming Rep.beta derivative at zero, K_e(0)=1 and the
  native site prior factors. Only the 8 edges meeting the observable's
  root contribute to its covariance sum. The first response of the
  origin identity-signature event is
  530543335147550623161368/2343787760459876276195325. This is neither
  a positive-beta contraction nor a gauge integral. Higher derivatives
  require connected cumulants and same-edge contacts.
- E07: use standard fixture resources plus `FACTOR_SHA256SUMS` in
  `e07_d4_fixture`. With OPENBLAS_NUM_THREADS, OMP_NUM_THREADS and
  VECLIB_MAXIMUM_THREADS all 2, run `python -W error -B factored_restart_fixture.py`.
  Independently reproduced receipt bytes, with one factorization and three
  solves (fused 48 and separate 24+24). Numerical differences were
  1.74e−18 in the Schur solution and 8.40e−17 in D4/J, but outputs across
  layouts were not byte-identical. The receipt verifier predicates bind
  partition and numeric tolerances; never merge across layouts by treating
  hashes as equal. No factors persisted, full 2592 RHS run or GPU.
