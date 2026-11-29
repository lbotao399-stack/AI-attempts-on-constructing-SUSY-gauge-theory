# Full winding Gram: a sufficient, gauge-covariant bare Wilson screening certificate

Use the original adjoint Wilson action, compact unitary shifts with the AP spin seam, and the orientation/real-mode result of #160 d7f7b8a2dd5eaf982c4fdc912934c89cc31d97bd. The earlier C15 temporal flat-holonomy counterexample remains valid: zero plaquettes alone do not bound the gap. This note adds a global sufficient operator inequality without assuming gauge fields near a trivial chart.

Let L_mu be the full directional sizes and M_mu(x) the oriented full based winding in the adjoint representation with the spin seam sign; thus T_mu^L_mu acts by M_mu(x) at x. Define the positive color Gram block
  G(x) = (1/2) sum_mu (I-M_mu(x))* (I-M_mu(x)) / L_mu^2.
For any spin-color field v (not necessarily an eigenvector), the telescoping identity and unitarity give
  ||(I-T_mu^L_mu)v|| <= L_mu ||(I-T_mu)v||.
Consequently, retaining all directions,
  Re<v,D(0)v> >= sum_x <v_x,(I_spin ⊗ G(x))v_x>.
Every local gauge transformation conjugates G(x) orthogonally. If g=min_x lambda_min(G(x))>a, then Re spectrum(D(0))>a and the bare oriented Pfaffian is positive at m=-a, with the quantitative pointwise bound |P_U(-a)| >= (g-a)^(6V). This last step bounds each of the 6V monic Pfaffian factors by modulus at least g-a. Conversely, existence of lambda with Re lambda<=a requires some site with lambda_min(G(x))<=a; a unit eigenvector puts at most a/delta mass on sites with lambda_min(G(x))>=delta. This is a necessary geometric localization condition for negative-endpoint sign sectors, not a statement about typical sampled gauge fields.

For a temporal SU(2) line alone the smallest singular value of I+Ad(P) is |tr_fund(P)|: excluding a band around trace zero is sufficient on that line. The all-direction Gram is strictly stronger than a scalar temporal test. For example, take flat commuting temporal holonomy i sigma_z and one spatial holonomy exp(i phi sigma_z), phi not in pi Z, with identity elsewhere. The time term has a two-dimensional color kernel, the spatial term a one-dimensional color kernel, but their intersection is zero. If theta=2 phi is the adjoint angle, G is diag((1-cos theta)/L_s^2,(1-cos theta)/L_s^2,2/L_t^2). The temporal trace-zero cutoff alone would reject this admissible family. Replacing the spatial holonomy by identity reproduces the known zero-mode obstruction.

No estimate of the actual weighted complement, no tagged Schur uniformity, and no normalized marked W or D sign follows. Pointwise review should compute all-direction Gram or a rigorously bounded surrogate with the correct source/gauge law rather than infer absence of low real modes from plaquettes or temporal antiperiodicity.
