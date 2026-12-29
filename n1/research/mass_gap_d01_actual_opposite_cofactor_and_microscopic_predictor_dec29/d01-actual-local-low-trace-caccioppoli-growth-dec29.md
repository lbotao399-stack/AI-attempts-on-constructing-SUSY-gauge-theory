# Actual local low trace growth via Caccioppoli: propagate coarse-grained Hardy bound to finer scale on true small-curvature balls

Deterministic actual low geometric supplier, valid for arbitrary rank, no basis-dependent local D norm. Uses original half-overlap locality (uniform admitted Wilson kernel gap), original native Wilson quadratic form L_cov≤14 D†D+W* (positive scalar plaquette majorant on actual support, same AP lifts), ordinary lattice covariant Kato and 4D discrete Sobolev for compact support. Same original physical gauge and E=1_{|D|≤t} true full spectral projection incl zero as appropriate, no statistical independence. Goal partial-dual H from packet38. No actual curvature-event probability or score.

For fine lattice balls B_R(z) of radius R lattice units (R≥4, fixed torus with R≤n/20), define M(R,z)=Tr[1_{B_R(z)} E]=Σ_{x∈B_R}ρ_E(x). Let V orthonormal frame for entire E. Choose scalar cutoff χ=1 on B_{R}(z), support B_{2R}(z), Lipschitz C/R, periodic lifts. Suppose true W* on support plus fixed original plaquette margin has ℓ² norm≤ε_* for sufficiently small universal constant (bare lattice curvature norm, no factor a). By compact support Sobolev and covariant Kato, each χv_l obeys
  ||χ v_l||_{ℓ4}²≤C <χv_l,L_cov χv_l>.
Actual Wilson inequality and Hölder
  <χv_l,L χv_l>≤14||D χv_l||²+||W*||_{2,halo} ||χv_l||_4².
Absorb using ε_*; sum over all native frame columns (possibly large rank). Crucial localized energy identity from full invariant frame:
  ||χ D V||_HS² = Tr[χ² D E D†] ≤ t² Tr[χ² E] ≤t² M(2R,z),
by normality and |D|≤t on E. Do NOT assert this bound for one chosen v with its own local mass; full trace is necessary. For commutator use exponential D kernel and cutoff Lipschitz:
 ||[D,χ] 1_{B_{3R}}V||_HS≤C R^-1 √M(3R,z);
 ||[D,χ] 1_{B_{3R}^c}V||_HS≤C e^{-cR} √rank E.
First via Schur kernel norm O(R^-1); second χ=0 on far inputs and output χ supported at distance R, true exponential kernel and Schur. Can improve last tail by sum over shells, but rank cap not needed in stated formula. Thus
   Σ_l ||χv_l||_4² ≤ C[(t²+R^-2)M(3R,z)+e^{-cR} rank E].
For subball 1≤r≤R, ℓ4→ℓ2 Hölder volume≤Cr⁴ gives true growth
   M(r,z)≤C (r/R)²(1+(t R)²) M(3R,z)+ C r² e^{-cR} rank E.       (1)
Original AP seam handled in compact lift; constants independent rank,N; actual W* signed majorant only used positive smallness on support. No smooth bare field assumption outside ball.

Consequence for coarse-grained Hardy price. Suppose for ALL physical centers z tested, curvature smallness on B_{2R} with fixed R (or scale-dependent R with uniform constants), tR≤C, and coarse mass growth at radius 3R
     M(3R,z)≤K (aR)² .
Then for all 1≤r≤R (lattice units)
     M(r,z)≤C K (ar)²+C r² e^{-cR} rank E.
Therefore contribution of fine-scale dyadic shells a≤r_phys≤aR to inverse-square potential sup_z Σ ρ_E(x)/clipped(a_j,dist)^2 bounded by
   C [K + a^-2 e^{-cR} rank E] (1+log R)
for any partial a_j between a and aR (clipping only improves). For outside scales ≥aR use already-certified coarse Hardy potential. If R≥C' log(1/a) with sufficiently large C' and rank≤poly/subexp, exponential far error paid. However curvature ℓ²-smallness on such large microscopic R ball is NOT automatic from original weak-plaquette threshold, and on fixed physical R it is far stronger still. This source identifies precise deterministic geometric propagation: once coarse Hardy bound and true local critical curvature bound is registered, microscopic spikes cannot break finer partial dual H except the explicit tail. Using only bare weak cutoff gives ℓ² W*≤C R² t_N, small for much smaller R≤x_N^δ, δ<1/4; then exponential tail times a^-2 may be too large in global H. One can retain shell-local tail instead of rank to seek improvement, but no current rate claimed.

Original small-curvature complement: for microscopic/polylog balls with R⁴t_N²≪1 a violation of the ℓ² threshold forces actual failed plaquette energy excess (as original Startup strengthened reserve), but fixed threshold action cost yields only its explicit fixed a-power and source-weighted higher moment coverage remains unproved. For physical or large mesoscopic balls, absolute curvature floor may be entirely supplied by weak plaquettes; no generic rarity. No actual growth law or score.
