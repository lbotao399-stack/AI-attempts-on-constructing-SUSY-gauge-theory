# Positive-measure exterior cylinder for a source overlap with the full interleaved kernel

This converts e07_one_link_interleaved's fixed-outside construction into a valid explicit source overlap for the actual full E07 integrand, not a useful normalization bound. Original N_s=N_t=6, β8, a=.25 (bare m=0), Wilson all 648 spatial links, AP physical model and genuine one-particle F_11. Set v=v_W, f the full native zero-momentum magnetic source, K all spatial Wilson convolution links, and g=K[v F_11 f]. The target here is ∫v||g||², the positive one-particle lower stage of e07_one_particle_gaussian. No claim about full thermal denominator or ABS sign.

## Quantitative conditional source response on a true Haar cylinder
Choose the single link e from the previous receipt, and denote by f0(u) the exact f with every outside link identity, u=U_e. For outside field W in C_δ={all 647 outside link quaternion distances from I≤δ}, δ=10^-440, native clover products telescope: a leaf changes by at most 4δ, each plane by 8δ, and real orthogonal Pauli rows give ||f−f0||≤8√648 δ<300δ. Also ||f0||<2 pointwise and J=∫v0||f0||²>7e−4 for v0=e^(-32+32w_e) by the previous exact one-link result. Wilson scalar plaquette traces change by at most 4δ, so |log(v/v0)|≤8*648*4δ<1/2 and 1/2≤v/v0≤2.

For original B_space=I−a H_s/2, 1/4≤B_space≤7/4, det B_space≤1 by AM–GM and Tr B_space=q. Norm A≤3a, so S=B_space+A†B_space^-1 A satisfies 1/4≤S≤4. Thus true F_11=a√(det B_space det S) S^-1 has ||F_11||≤2^1296<1e391; retained lower c=d_free(.25)/8>1e−31/8. These bounds are uniform over all gauge fields, not frozen F. Hence on C_δ,
   I(W)=∫_u Re[f0(u)† v(U) F_11(U) f(U)] du
        ≥c J/2−2*2*300 δ 10^391 >1e−36.
Off this cylinder |I(W)|<1e394, since v≤1 and ||f||≤√2592. One positive-measure cylinder is thus really present, but the complement need not have a sign and cannot be ignored.

## Retain true all-link K with finite source localization, not compressed K
Let L=10^889 and p(W)=product outside links of [(1+w_l)/2]^L. This is a genuine finite quaternion polynomial, nonnegative. Outside C_δ at least one factor has (1+w_l)/2<1−δ²/4, so p≤exp(−Lδ²/4)=exp(−2.5e8). On stronger C_r, r=10^-447, Bernoulli gives p≥1−647 Lr²/4>1/2. Positive-hemisphere quaternion cap has Haar mass ≥r³/1000 per link: choose imaginary cube [-r/4,r/4]^3 whose points give distance≤r, and coordinate density >=1/(2π²)>1/20. Thus Haar(C_r)>10^-869568. This is an exact product Haar before inserting v or F; v,F and their actual dependence were already bounded, no independence of a physical Gibbs exterior is assumed.

Each p factor is degree ≤L, decomposes into finitely many irreps ≤L; q_L>0 is lowest positive normalized one-link K eigenvalue in this band (Wilson I_(n+1) monotonic). Define ψ=f0 · K_out^-1 p as a FINITE polynomial inverse, never an inverse on all L². f0 is fundamental on e, so Kψ=q1 f0 p exactly. ψ need not itself be invariant; project it with physical Gauss P_G. Since g is physical and K commutes P_G, the overlap is unchanged. Gauss projection is a contraction in v^-1 metric (v gauge invariant). Since K selfadjoint and retaining *all* links,
   Re <P_G ψ,g> = q1 ∫ p(W) I(W) dW > 1e−870000,
using the positive inner cylinder and bounding, not dropping, the off-cylinder tail 1e394 exp(−2.5e8). Thus this is a legitimate source overlap of the unconditioned full g, not the norm of a restricted or independent kernel. Cauchy with original metric yields
   ∫ v||g||² > 10^-1751000 · q_L^1294.
Indeed ||ψ||²_(v^-1)≤e^10368 ·(3/2) q_L^-1294, with ||p||≤1. Positive exact lower, but the finite-degree inverse factor and outside mass are vastly too small to help the thermal threshold; the polynomial is not executable as a dense representation. The derivation is a localized proof-only primitive. Do not present it as spatial extensivity, global BB ratio, practical runtime, or actual ABS sign. No sampling/solver/Git.
