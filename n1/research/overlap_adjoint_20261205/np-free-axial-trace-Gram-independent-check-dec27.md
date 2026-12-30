# Exact independent free curvature Gram check for the axial/trace normalization target

27 December 2026 UTC. Independent algebraic numerical-oracle check, not interacting renormalization. Uses the native free donor covariance for canonically rescaled fields, G_{\mu\nu}^{ab}(x)=δ^{ab}δ_{\mu\nu}/(π²|x|²). Strip the common π^-2 r^-4 in each F-pair and write n=x/r. The second derivatives of 1/r² are H_{\mu\rho}=−2δ_{\mu\rho}+8n_\mu n_\rho. Consequently the six independent curvature pairs have covariance
$$
 C_{\mu\nu,\rho\sigma}
 =-\delta_{\nu\sigma}H_{\mu\rho}+\delta_{\nu\rho}H_{\mu\sigma}
 +\delta_{\mu\sigma}H_{\nu\rho}-\delta_{\mu\rho}H_{\nu\sigma}.
$$
Use the color-diagonal invariant Gaussian and symmetric six-by-six quadratic matrices Q,P: Q_{(\mu\nu),(\rho\sigma)}=ε_{\mu\nu\rho\sigma}/4, P=I/8 (ordered μ<ν). Q is the index-normalized density after the additional π^-2 factor, not the instanton number (ν=4k); P is the plaquette action scalar in the normalization of the companion trace note. Wick connected pairs are 6 Tr(A C B C^T) for three colors. Exact rational arithmetic at four independent rational unit vectors gives Q-Q −36, P-P +9, Q-P zero in the stripped units, with the extra index π factors restored as
$$
 \langle Q_{\rm index}(x)Q_{\rm index}(0)\rangle=-36/(\pi^8r^8),\qquad
 \langle P_{\rm action}(x)P_{\rm action}(0)\rangle=9/(\pi^4r^8).
$$
Orientation reflection turns the pseudoscalar's reflected norm positive. Replacing index by instanton number changes the former pair by 1/16, an exact normalization control. The standalone checker passes 12 exact direction-dependent Wick assertions and the factor-four control. This independently corroborates the free constants in np-physical-index-clover-gram-leading-normalization-dec27.md and np-absolute-anomaly-trace-local-coupling-score-dec27.md. It does not identify the interacting literal finite current with clover or prove the required anomaly constant product \(r_J\bar r_J \mathfrak b\).
