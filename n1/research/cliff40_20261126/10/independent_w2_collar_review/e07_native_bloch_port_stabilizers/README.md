# E07: exact reduction in charged right-hand sides

This refines the native symmetry reduction at [the 432-to-168 sector fold](../e07_native_bloch_symmetry_fold/README.md) and [the charged-sector certificate](../e07_native_zero_twist_certified/README.md). It uses the same original Ward/coherent-source pins, marked link, projectors, and AP seam. No additional inverse is computed.

Two verified stabilizers save solves, separately from folding the grid:

- For k_b equal to 0 or 6, b-reflection preserves the sector and each endpoint. The two rank-two Wilson source columns have opposite reflection eigenvalues. Solve a single mixed parity input at an endpoint; its reflected solution supplies the other independent column there.
- For k_a=0, compose the j-Weyl and charge-reality map with b-reflection. It stays in the sector even for generic k_b, and swaps endpoints antiunitarily. It carries the forward-spin projector source span to the backward-spin source span, so the opposite endpoint solutions are reconstructed, not independently solved.

Per k_j, the four strata cost 2×1 (both stabilizers), 5×2 (only endpoint swap), 2×2 (only b-parity), and 5×4 (neither). At twelve k_j this is 24, 84 and 60 representative sectors requiring one, two and four right-hand sides, respectively. Thus **432 RHS**, versus 672 for four RHS in each of the folded 168 sectors, or 1,728 without either reduction. Work with actual full solution vectors and the spin/endpoint action before extracting the compressed columns; the scalar columns alone generally cannot be reflected. On a generic sector, gamma5 Hermiticity alone leaves a Hermitian perturbation on the single unqueried input line after three RHS, so it does not give a three-RHS reconstruction.

    python3 -I -B packet/verify.py ../e07_native_bloch_symmetry_fold/packet/verify.py COHERENT.md current_and_ward.md ../e07_native_zero_twist_certified/packet/verify.py

The exact checker validates the prior native stencil/angle/AP identities, then the spin parities, mixed-column reconstruction, antiunitary endpoint exchange, and the full count. The first zero-twist sector remains the only one with a solved native sign. Counts are a constructive solve schedule under known symmetries, not a lower bound against all possible methods or a result for the full conditional.
