# Counterexamples to three tempting substitutions

- B08 one-sided reset (PR #173, `6f35f9b6`, Eq.17): the interface in
  `b08_bracket_gate/reset_eq17_gate.py` requires a trusted same-history
  lower face/negative residual, gain, separate kept background/activity
  terms and a positive residual on the upper target. It uses full
  interval-product arithmetic, notably when the kinetic multiplier is
  negative. One synthetic positive and four denials in
  `python -B reset_eq17_test.py` independently passed. The physical
  input remains absent: in the actual stripe, the factor 16384 h²
  appears both in contrast upper and kinetic lower and cancels. This is
  not a certificate of native nonemptiness or both shooting faces.
- C15: `c15_native_bond_fixture/signed_two_field_conditioning.py`
  exercises the native 324-link tag kernel with two fixed fine fields,
  fixed V and deliberately constructed signed fine weights.
  `python -W error -B signed_two_field_conditioning.py` with mpmath ran
  successfully. Conditionalization retaining the kernel equals the
  exact full sum, and approximation error attains 7δ. Cancelling the
  kernel *outside* the fine field integral flips the output's sign.
  Scalar beta compatibility does not make the ratio-3 fixture an
  admitted Calendar or establish physical sign.
- C16: `check_two_probe_orbit.py` under `c16_native_projector` computes
  an exact nonzero 2×2 determinant for two native rows in a
  reflection-invariant **quadratic** subspace. Third-row modification
  is a counterexample to using it for the general log action. The
  independently replayed `check_signed_score_rotation.py` compares
  mixed native terminal-score polarization with the direct mixed
  contact + signed covariance; symmetry kills it only with actual
  reflected law, fixed base and opposite parity. Imbalanced control
  gives −7/25. No running couplings or official score changed.
