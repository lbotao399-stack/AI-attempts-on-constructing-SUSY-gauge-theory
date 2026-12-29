# Caccioppoli far-tail improvement: coarse Hardy potential itself pays exponential tails, no rank error

Continuation of local low trace Caccioppoli note, same actual E entire projector trace and true local small ℓ² curvature on B_{2R} plus original margin, R≥4, tR≤C. Let
 V_R = sup_{z phys} Σ_x ρ_E(x)/([max(aR,dist_phys(ax,z))∧1]^2)
be actual coarse-grained Hardy potential at scale aR (aR≤d/20, and can assume ≤1/4). Unlike using a global rank times exponential tail, V_R controls every local shell directly. For lattice ball radius h≥R,
      M(h,z)≤ V_R (min(a h,1))²≤V_R a² h².
In particular M(3R,z)≤9 V_R a² R².

Use same χ support B_{2R}, exact energy ||χDV||HS²≤t² M(2R,z), near commutator norm≤C/R. Divide far inputs B_{3R}^c into rings S_m=B_{(m+1)R}\B_{mR}, m≥3, through torus. Cauchy-Schur exponential kernel gives
 ||[D,χ]1_{S_m}V||HS ≤ C exp[−c (m−2)R] sqrt(M((m+1)R,z))
                           ≤ C exp[−c(m−2)R] a(m+1)R √V_R.
Indeed χ input zero and χ output separated at least (m−2)R, AP sign irrelevant, row/column exponential sum; no site count. Sum HS norms first by triangle over all rings, then square; ≤C a² R² e^{-c'R} V_R≤C a² V_R. Near energy similarly R^-2 M(3R)≤C a² V_R, actual χ D term t² M(2R)≤C a² V_R as tR≤C. Same local Wilson/Hölder absorption therefore gives Σ||χv_l||_4²≤C a² V_R, hence
       M(r,z) ≤ C (a r)² V_R      for all 1≤r≤R.
Assuming true small-curvature condition at all tested centers, dyadic integration from mesh a to physical aR yields
       V_1 ≤ C(1+log R) V_R.
For intermediate clipped a_j∈[a,aR], bound ≤C(1+log(aR/a_j)) V_R. Outside aR exact potential weights agree, inside use previous growth. This removes artificial a^-2 e^-cR rank loss and permits microscopic/polylog R where the actual weak plaquette threshold yields local W* ℓ² small on good regions. No possibility claim on bad/strong curvature centers; rough local curvature actual source rarity still needed. No grade.
