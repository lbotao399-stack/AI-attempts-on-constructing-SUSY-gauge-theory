# Fractional positive-component low filter: exact interpolation reduces rough rare branch without collective frame

Signed 947_breaking_scope, Dec27. New rigorous operator reduction, conditional actual fractional *row-sum* input. This avoids the false deterministic finite terminal frame and avoids incorrectly summing local input norms. No full D01 proof.

Let C=H^-1 on original positive-p0 stratum, H=D†D. Let E_s=1_{H≤s²}, s=aδ. For any PSD covariance component 0≤B≤C (e.g. exact rare Schur term from D01-microscopic-rough-Schur-sparse-IMS-rare-inclusion-dec27.md), for 0≤θ≤1:
    ||E_s C^-1/2 B f||² ≤ s^{2θ} <f,B^{1+θ} f>.                         (1)
Proof: restrict input to supp B and use spectral powers there, with imaginary powers unitary. On complex strip 0≤Re z≤1 set F(z)=E_s C^-1/2 B^{(1-z)/2}. At Re z=0 its operator norm ≤1: ||C^-1/2 B^1/2||≤1 by B≤C. At Re z=1 its norm ≤s since ||E_s C^-1/2||≤s, with P_suppB on right. Finite-dimensional three-lines theorem (test unit vectors) gives ||F(θ)||≤s^θ. Multiply on right B^{(1+θ)/2} f. This is exact same-history, no commutation of B with E, no terminal low-space observation assumption. Endpoint θ=0 is unfiltered susceptibility; θ=1 uses potentially divergent inverse-square. Interpolation permits θ just below1.

For actual rare Schur B=L M_r^-1 L†, L=L_high L_rare, deterministic ||L||≤poly(x) and l1 row/col kernels polynomial (from stable rough gap and local Green). Let p=1+θ∈[1,2]. By operator convexity of t^p on [0,∞), Jensen for rectangular contraction A=L/||L|| (dilate by zero/complement to unital) gives
 B^p ≤ ||L||^{2p−2} L M_r^{-p} L†.
Thus actual f_v=a² h_v(U), bounded ||h_v||≤poly(x), obeys y=L†f, |y_i|≤a² poly(x) on rare rows. No summing local f_I and discarding cross terms:
 E0 <f,B^p f> ≤a^4 poly(x) Σ_{i,j} E0 |(M_r^{-p})_{ij}|.
Coordinates outside adaptive rare rows are extended by zero before expectation, original normalized p0; p0=0 stratum original limiting positive coefficient if needed. This is a true all-profile sufficient condition, not a product of expectations.

If the actual source-weighted rare fractional inverse obeys spatial l1 estimate
    V^-1 Σ_{i,j} E0 |(M_r^{-p})_{ij}| ≤ poly(x) e^{-ω_N},                  (2)
then by V=O(a^-4),
 E0 ||E_s C^-1/2 B f||² ≤ C a^{2(p−1)} δ^{2(p−1)} poly(x) e^{-ω_N}.
For strong action rare ω_N≥b log1/a fixed b>0, take p=2−b/4 (or any p∈(1,2) with 2(2−p)<b), and the desired a² δ^σ bound follows with a genuine power spare. This avoids a full inverse second moment or complete t² level-repulsion to physical arbitrarily tiny λ. For dense-count rare or ordinary flags with ω_N≫log x but ω_N=o(log1/a), a varying p_N=2−ω_N/(4 log1/a) works IF (2) has a uniform or polynomial (2−p_N)^−1 constant; then 2(p_N−1)≥1 eventually, so δ^{2(p_N−1)}≤δ for 0<δ≤1. The remaining poly(x) is beaten by e^{-ω_N/2}. If ω_N=x^c or S², (2−p_N)^−1≤poly(x); logarithmic endpoint divergence is therefore acceptable. No fixed a^{-ε} loss is acceptable for this superpolylog-only branch.

## Exact nature of the remaining estimate
Condition (2) must be proved for actual nonlocal Schur rare kernel under original p0, including both distant rare clusters (possible broad opposite partner) and adaptive source-weighted rare positions. A separate diagonal fractional-moment bound is not enough: PSD can have offdiagonal correlations coherent across a growing number of rare rows. A sufficient stronger form is a rowwise
 E0 |(M_r^{-p})_{ij}| ≤ C_p poly(x) e^{-ω_N}(1+d(i,j)/poly(x))^{-(4+η)}
uniform fixed microscopic anchor i, with C_p at most polynomial in 2−p inverse. Local rank2 relative coarea may supply a diagonal moment for p<2, but does not itself supply the spatial decay, especially broad modes and clustered resonances. This identifies the precise replacement for impossible deterministic physical collective frame. No coarea, decay, local angle or broad-partner assumption has been silently established here. The regular high G and regular observation components remain separate.

