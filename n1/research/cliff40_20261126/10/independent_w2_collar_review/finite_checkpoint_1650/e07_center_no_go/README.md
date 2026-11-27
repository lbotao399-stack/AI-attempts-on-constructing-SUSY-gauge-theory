# Adjacent BB: native local center weight is unbounded relative to kinetic transfer

Original β8 N_s=6 normalized gauge convolution K with exact Wilson one-link eigenvalues q_n=I_(n+1)(8)/I_1(8), acting as Fock identity before physical gauge projection. See e07_adjacent_native_trace and e07_modal_center_obstruction. The local conditional proof proposal tested: change one spatial link by the center sign, use the completely bounded change in v_W to transfer a local magnetic variance lower through the same K/H normalization. The absent step is not just noncommutation: for the actual local scalar weight multiplier, the corresponding K-form norm is unbounded even on gauge singlets.

Choose a spatial link e and one of its four incident spatial plaquettes P. Write r_e(U)=v_W(C_eU)/v_W(U)=exp(−16 Σ_{Q∋e} w_Q), where w_Q is scalar quaternion coordinate of U_Q. Thus e^-64<=r_e<=e^64. All fermion adjoint hopping/Bogoliubov factors are unchanged by this simultaneous center conjugation. For nonzero real s, consider multiplication by r_e^s. It includes both the full and half weights and both directions of reweighting.

Let u_n(U)=χ_n(U_P) times constant physical Fock vacuum, with χ_n the character of the (n+1)-dimensional rep. These are normalized gauge-invariant physical states by integrating a fundamental link of P. Segment P has four distinct links and χ_n(U_P) is exact irrep n on each, so Ku_n=q_n^4 u_n. Each of the other three Q touching e has a unique spatial link absent from all the other Q's and P (verified in the native geometry). Haar-integrate those links independently: for c_s=∫ e^(−16s w) dU>=1,
    <u_(n−1), r_e^s u_n> = c_s³ ∫ χ_(n−1)(U)χ_n(U) e^(−16s w(U)) dU.
For n>=1 the character product is χ_1+χ_3+...+χ_(2n−1), multiplicity one; the expansion of exp(+16|s|w)=exp(8|s|χ_1) has all nonnegative character coefficients and first fundamental coefficient >=8|s|. When s>0, all odd coefficients have the same negative sign by U→−U; when s<0 all are positive. Therefore the matrix element's modulus is >=8|s| with no cancellation.

Project the output onto u_(n−1):
    <r_e^s u_n,K r_e^s u_n>/<u_n,K u_n>
       >= 64 s² (q_(n−1)/q_n)^4
       >= 64 s² ((n+1)/4)^4 →∞.
The last step follows by termwise ratio of positive Bessel power series I_(n+1)(8)/I_n(8)<=4/(n+1). This is an exact physical counterexample to any uniform C_s in (r_e^s)† K (r_e^s)≤C_s K and similarly disqualifies applying that same argument to half-weight or inverse. It does NOT rule out a comparison restricted to a witnessed spectral distribution of the actual magnetic-source states. All u_n are legitimate pure trial vectors, not samples or an assertion the Gibbs state contains these modes at appreciable weight.

Consequently local conditional Haar variance plus the exact bounded Wilson ratio does not by itself transfer the lower margin to the adjacent physical trace H. A successful approach must keep actual normalized low/high representation weights or prove another structure specific to H; in particular the original zero-momentum plaquette cross terms cannot be dropped. No BB(1) certificate, no ABS denominator claim, no samples, no solve or Git.
