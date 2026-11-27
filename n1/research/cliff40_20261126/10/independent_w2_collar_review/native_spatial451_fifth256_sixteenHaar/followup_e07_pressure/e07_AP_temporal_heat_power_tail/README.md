# Native AP temporal heat: rigorous center-resolved power tail and scalar certificate

Original N6 AP m0, beta8. Keep exact original V=v_W F and common S1=∫v_W F00. The just-proved true AP K0 paired residual <128 nats leaves Δ_heat<96.501326048 nats sufficient in the actual heat endpoint response. This packet removes an infinite endpoint tail and gives an independent positive two-spatial-replica upper design. Neither evaluates the principal temporal gain at actual K8.

## Native power interpolation with explicitly bounded physical tail

Let K be the original normalized beta8 product Haar heat, and define B_theta=V^1/2 K^(theta/2) restricted to true Gauss physical, Z_theta=||B_theta||_12^12. Original beta8 is theta=1 and gauge-constant (K0) is theta=∞, no interpolation of fermion source. Complex Schatten interpolation implies log Z_theta convex: K's imaginary powers are unitaries commuting with Gauss, so the strip analytic F(z)=V^1/2 K^(z/2) has constant boundary norms along imaginary direction on each boundary. Trace derivative on actual physical (and symmetry-restricted) Hilbert is d log Z_theta /d theta =6 Tr(rho_theta log K). Thus normalized temporal pressure Δ_heat=6∫_1^∞ Tr(rho_theta [−log K])d theta, with positive decreasing integrand. True high angular moments still needed on [1,80].

For tail use true physical local Z2 Gauss constraints: Fock adjoint does not transform under center, so angular labels n odd incident on a site must have even total parity. In product Haar diagonal of larger local-center projected heat, each angular projector has diagonal (n+1)^2, so
    k_c(theta)=A_e^648 Σ_{even subgraphs Γ} (A_o/A_e)^|Γ|,
where A_e,o are even/odd sums of (n+1)^2 q_n(8)^theta on each raw link. This bounds physical projection but does not set it equal. The N6 3D nearest-neighbor graph has 216 sites degree6 and no cycles shorter than4. Every even subgraph decomposes into edge-disjoint simple cycles; product over all simple cycles majorizes weighted sum. Number length ell ≤216*6*5^(ell−1)/(2ell). Hence with x=A_o/A_e and 5x<1,
    log k_c ≤648 (A_e−1) + (216*6/(2*5*4))(5x)^4/(1−5x).
This is a true topology improvement over charging unphysical open n1 edges.

Subtract B_∞=V^1/2 P_0 and bound its difference norm via larger center-only projector. The positive angle-kernel square away from constants has diagonal k_c(theta)−1. A point-integral rank-one operator representation and Schatten6 triangle give
    ||B_theta−B_∞||_12² ≤ S1 e^(128/6) [k_c(theta)−1],
using the uniform native ||F/F00||_6 bound on every spatial gauge, not replacing field by a frozen state. Also ||B_∞||_12≥sqrt S1 by native physical vacuum and Jensen. Thus
    0≤log Z_theta/Z_∞ ≤12 log[1+e^(128/12) sqrt(k_c−1)].
This tail is for total physical AP (needed for our valid upper); odd projection need not use vacuum lower. check.py exact rational Bessels and factorial tail prove theta72 tail <.33 nats, theta80 tail <.04 nats. It follows that a finite true ratio log(Z_1/Z_80)<96.46 nats suffices. Endpoint differences are not measured. Integer theta kernel is normalized beta8 Wilson convolution, hence positive with exactly same matter factor; can do successive finite relative bridges without a fractional heat-kernel pointwise positivity assumption. An integral upper with trace-weighted angular intervals and monotone rectangle error is also valid. Just the center diagonal at theta1 cannot suffice: even-only term A_e(1)^648 already ≥(1+9q2)^648, very large; actual continuous Gauss/matched spatial law must do the work at early theta.

## Independent cheaper scalar upper retaining actual paired spatial law

Let π1(U)=v_W(U)F00(U)/S1 exactly. Define C_j=Tr_gauge,Gauss [(K^1/2 π1 K^1/2)^j]. In original positive kinetic kernel of the six spatial slices and true site holonomy H, the exact normalized AP Fock factor is Tr_F[Γ(H) G(U_6)...G(U_1)], G=F/F00. Its modulus ≤∏||G(U_i)||_6≤e^128 by noncommuting Schatten Hölder and unitary Gauss rotation; no ignoring temporal holonomy or changing gauge distribution. Since all normalized K8 gauge kernels and π1 factors are positive, integration yields
    Z_total(K8,P1)/S1^6 ≤ e^128 C_6.
Thus log C6<96.501326048 suffices independently of measuring temporal Pf pressure. C6 is a scalar matched spatial law trace, not bare K, not a surrogate spatial Wilson without F00.

Even C2 suffices with weaker Jensen ceiling C6 ≤ C2^3 (Schatten order). Exact normalized
   C2=E_{U,V~π1 independent} K_Gauss(U,V)^2,
where K_Gauss(U,V)=∫_h ∏_ell [e^(8 ReTr(U_l[V^h]_l^-1)/2)/z(8)] dh with all 216 site holonomies. Equivalently use one Haar site-gauge factor in the two-slice cycle, since two Gauss projections multiply to the same projector and π1 gauge invariant. Therefore a direct positive two-spatial-replica upper log C2<32.1671 is sufficient, without a 4D Pf shot or nonpositive temporal sector subtraction. None of these paired averages are computed here, and earlier archive fields are not distributed under π1. This is a precise finite measurement gate, not a report of success. No GPU, chain or publishing.

Replay python -B -W error check.py (exact upper inequalities and displayed logs).
