# Actual weak local gauge chart: low trace density L∞ bootstrap and fourth-power growth

A stronger deterministic geometry supplier than local critical-curvature Caccioppoli. Uses actual admitted Wilson kernel gap/overlap locality, literal AP free reference, and local axial gauge from true weak plaquettes. No global flatness assumption: reference comparison only in local chart; far-link differences exponentially screened. No actual weak-event or weighted rarity claim and no score. Entire invariant E low trace frame, no individual adapted eigenvector estimate. Fixed period, R lattice units ≥8, R≤n/(large fixed constant), aR≤1/4, true |D|≤t on E, tR≤C. Let V orthonormal frame for E, ρ_E=||V(x)||_HS², and V_R its actual coarse Hardy potential with physical clip aR as previous note. On original B_{C R}(z) chart (say radius 20R in a lift), suppose every true plaquette chord ≤s_w and R³ s_w≤C0. This is an actual small weak local chart (e.g. R≤x_N^δ, δ<1/6, original weak threshold x^-1/2+o), not typicality. On true kernel E includes zero, no D inverse on E used.

1. Local gauge and free parametrix.
Choose actual coordinate-tree axial gauge from center within lifted B_{20R}. Each adjacent link in the inner chart is closed by two fixed coordinate paths of length O(R) and that edge; reorder via at most C R² elementary plaquette swaps (conservative bound) on same lift. Telescoping unitary chord gives common gauge link distance from identity δ_link≤C R² s_w. Extend this site gauge arbitrarily outside chart (unitary rotations preserve HS site norms and AP seam transitions; chart has fixed lift). Let D0 be trivial flat adjoint AP free half-overlap on same torus in this frame. Both actual and free Wilson kernels have uniform contour gap. Exact resolvent difference for sign insertion D−D0=Δ_loc+Δ_far: split finite Wilson hop differences whose bond ends are in inner chart (local small ≤δ_link) and outside. Kernel bounds
   ||Δ_loc(x,y)||≤C δ_link exp(−c dist_lat(x,y)),
   ||Δ_far(x,y)||≤C Σ_{far bond endpoints z'} exp(−c dist(x,z')) exp(−c dist(y,z')),
as previous actual defect resolvent proof, no interpolating U. For outputs in B_{10R}, far endpoint separated by C R (choose margin actual inner 15R), so far kernel has extra exp(−c R) and/or decay in input distance. In particular by geometric shells and coarse Hardy bound M(h,z)≤V_R(a h)² for h≥R, for cutoffs χ supported B_{10R},
   ||χ Δ_far V||_{ℓp(HS)}≤C a R e^{−c'R} √V_R
for p≥2 (use p≥2 monotonic lattice counting norm, far kernel Schur per input shells; all near inputs get e^-cR too). Δ_loc on inputs in enlarged actual support map ℓp norm ≤C δ_link; restriction of outputs inner vs inputs a distance cR away similarly exponential far tail. Constants fixed, no rank factor.

Free AP D0 inverse kernel bound
   ||G0(x,y)||≤ C(1+dist_lat(x,y))^-3.
Proof: exact free half-overlap symbol has unique simple physical pole k=0 with ℓ-th derivatives O(|k|^-1−ℓ), smooth elsewhere, AP excludes zero. As in previous localized defect note dyadic smooth shell scale κ, kernel C_M κ³(1+κ dist)^−M by signed AP periodization/summation by parts, lowest shell O(n^-3). Sum dyadic shells yields bound above uniformly n. Thus for radius C R, truncated kernel ℓ^{6/5} norm≤C R^{1/3}: sum shell d^3 d^-18/5 to R scales R^{2/5}, raise 5/6. Matrix HS convolution and discrete Young give local operator gains ℓ²→ℓ³, ℓ³→ℓ⁶, ℓ⁶→ℓ∞, each C R^{1/3} (1/p−1/p'=1/6). No endpoint HLS or logarithm.

2. Three nested cutoff steps, exact full-frame spectral operator.
Choose nested radii with fixed order-one margins inside chart, e.g. step1 χ_1=1 on B_{6R}, support B_{8R}, input norm on B_{10R}; step2 χ_2=1 B_{3R}, support B_{4R}, input B_{6R}; step3 χ_3=1 B_{R}, support B_{2R}, input B_{3R}. Each scalar cutoff Lipschitz C/R. Exact invariant frame D V=V D_E, ||D_E||≤t, so pointwise HS ||D V(x)||≤t ||V(x)||. Unlike single arbitrary low vector local estimate this uses full trace frame. In actual gauge
   D0(χ_i V)=χ_i V D_E + [D0,χ_i]V − χ_i (D−D0)V.
For each step, near RHS ℓp HS norm≤C(t+R^-1+δ_link)||V||_{ℓp(B_input_i)}≤C R^-1 times this local norm (our tR,Rδ_link bounds). Original exponential D0 kernel and Lipχ_i gives ℓp commutator O(R^-1); truncated inputs outside B_input_i have at least cR separation and exponential tail. For Δ use §1. RHS outputs on a fixed enlarged ball of scale R (e.g. χ_i supported plus margin) are the near source; outside output shells only the D0 commutator tails remain, input from cutoff support and exponential distances. Both near-source errors from far inputs and far-output tails have ℓp HS norm per shell ≤C a R (1+m)^C e^-c(m+1)R √V_R by exactly the local coarse Hardy mass bound, after decreasing c; for far output use cutoff input mass≤C a² R² V_R. No unweighted rank. Applying G0 to the near RHS on target ball uses truncated kernel ℓ^{6/5} ≤C R^{1/3}. For far RHS shells the kernel distances from target ≤O((m+1)R) and same Young local estimate with radius (m+1)R, so errors summed ≤C a R^{4/3} e^-c'R √V_R (polynomial factors absorb into e^-cR). Therefore for p_i=2,3,6 and p_{i+1}=3,6,∞,
  ||V||_{ℓ^{p_{i+1}}(B_target_i)}
       ≤ C R^-2/3 ||V||_{ℓ^{p_i}(B_input_i)}
           + C a R^{4/3} e^-c'R √V_R.                           (1)
All cutoff/source positions are original microscopic coordinates in common local gauge; actual external V matrices transform covariantly, norm invariant. Invert only D0 AP, not actual D (so kernels allowed).

Start ||V||_{ℓ²(B_{10R})}≤C a R √V_R by actual coarse potential definition. Three applications of (1) yield
      sup_{x∈B_R(z)} ρ_E(x)^{1/2} ≤ C (a/R) √V_R,
including all exponentially small errors (R≥8, fixed powers absorbed). Hence for 1≤r≤R,
      M(r,z) ≤ C r^4 a² R^-2 V_R
              = C (ar)^2 (r/R)^2 V_R.                          (2)
This is fourth-power local growth, stronger than prior critical r² Caccioppoli.

3. Consequence for partial dual and limits of applicability.
If actual true weak plaquette condition holds in B_{20R}(z) at every tested center, the inner dyadic contribution to full Hardy potential is geometric:
  Σ_{x:dist≤aR} ρ_E(x)/(max(a,dist)^2) ≤ C V_R Σ_{r≤R dyadic}(r/R)^2 ≤ C V_R,
so V_1≤C V_R, no logarithm. Constant is independent R,N (given local tR and R³s_w caps). For single center, same actual local bound and shell mass about that center. On original microscopic/polylog scales where all such weak plaquettes hold, this excludes spurious tiny-site spikes relative coarse density potential. It does NOT by itself make global V_R small: actual source-weighted large-scale adaptive concentration and bad weak neighborhoods unresolved. Nor can it be iterated across physical scales without same-history coarse effective principal operator comparison (earlier positive Woodbury locality is only one prerequisite). No claim bare gauge near flat at physical mesoscopic radii where R³s_w enormous, no occurrence or score.

Source caveat: exact flat free pole/derivative kernel and true local Wilson contour gap are previous peer accepted physical inputs; local coordinate-tree chart must be in simply connected lift with all swap plaquettes within actual weak tested B_{20R}. On finite torus use R small enough for this, not winding gauge. No gauge transformation chosen from low eigenvectors inside integration; pointwise unitary common frame only.
