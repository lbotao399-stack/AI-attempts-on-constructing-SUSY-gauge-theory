# C15 true diffusive finite-time localization of the physical thermal Dirichlet gradient

Use original first-b=3 full literal positive terminal body with C01 gap, actual AP/Wilson/collar, true single-link conditional expectations E_i, Q_i=I−E_i, H=Σ_i Q_i≥0, P_t=e^-tH. All operators are classical reversible gauge update operators; no positive massless fermion transfer. Original actual axial/discrepancy detector f_x has initial weighted gradient norm (Σ_i e^{2a d(i,x)}||Q_i f_x||²)^1/2≤Cβ^-1 for fixed small a. This is the old truthful two-fill anchored gradient estimate plus E Var_i≤E Var_adjacent-pair from same law, not a new assumption of quadratic Gaussian propagation.

## Exact weighted Dirichlet identity and localized negative correlation
For g_t=P_t f_x and u_i=Q_i g_t let E_w(t)=Σ_i w_i²||u_i||². Selfadjoint idempotence Q_i and ġ_t=−H g_t give, for any positive deterministic weights,
  E_w′(t)=−2 ||Σ_i w_i u_i||² − Σ_{i,j}(w_i−w_j)² Re⟨u_i,u_j⟩.
Derivation: symmetrize −2Σ_i w_i² Re⟨u_i,Σ_j u_j⟩ and split w_i²+w_j²=2w_iw_j+(w_i−w_j)². Thus only the NEGATIVE part of cross gradients needs a bound. Distant i,j share neither literal collar face nor rooted short stencil. Their actual two-link conditional law at fixed complement is between exp(±C e^-cd(i,j)) times an exact product comparator, by native determinant cross-ratio. Conditional one-link projections differ from the product projections in L² norm by O(e^-cd) times the appropriate product fluctuation, not full h: projection difference annihilates functions independent of the updated link, and bounded conditional RN ratio gives L² operator norm by Jensen. Product centering projections Q_i^0,Q_j^0 commute, so Re⟨Q_i^0 h,Q_j^0 h⟩≥0 exactly. Comparing the two vectors and the norm under the bounded RN ratios gives on each fiber a negative part bounded by C e^-cd times the product of its TRUE single-link fluctuation norms (variational characterization of conditional L² projections transfers norms with fixed constants). Average complements by Cauchy; for nearby use trivial Cauchy. Therefore for arbitrary h,
  Re⟨Q_i h,Q_j h⟩ ≥ −C e^-c d(i,j)||Q_i h||||Q_j h||.
This argument does not telescope nonadmissible hybrids and does not need a subcritical Dobrushin coefficient.

Choose w_i=exp(a d(i,x)), 0<a≤a0, fixed sufficiently small a0. Then (w_i−w_j)²/(w_i w_j)≤C a² d(i,j)² e^{a d(i,j)}. Weighted Schur summing the above localized negative part gives
  E_w′≤C a² E_w,   E_w(t)^1/2≤Cβ^-1 exp(C a² t).
This is a genuine DIFFUSIVE weighted thermal bound rather than e^{Ct} ballistic influence. It applies unchanged after subtracting an exact heatbath-invariant projection, which has zero Q_i gradient. This includes the index conditional mean on fibers where the index is constant: for one-link alternatives in the same small-cap admissible intersection the geodesic stays admissible, regardless of any additional vanishing of the density. The estimate never assumes that the index exhausts all invariant components. This avoids nonlocal index-subtraction difficulty of direct shell comparisons.

## Exterior derivative and true covariance
Let Π_R=E[·|outside B_R(x)]. Exact tower Π_R Q_i=0 for i inside B_R gives
  ||Π_R(f−P_t f)||_2 ≤∫_0^t Σ_{i outside}||Q_iP_s f||_2 ds
  ≤ Cβ^-1 t a^-d/2 exp(−c aR+C a²t)
by the weighted bound and lattice polynomial growth (weaken radial exponent). For a=L log R/R and t=c_L R²/log R, arbitrary fixed L large and c_L sufficiently small, error is C_M β^-1 R^-M for specified M. Thus exact true exterior Fisher now compares to diffusive running time with thermal prefactor, no loss at microscopic scales. Here d counts the actual spatial dimensions summed; for propagation in full spacetime the polynomial factor uses volume exponent four, which can be absorbed by choosing L; do not change an original temporal weight silently.

There is also a DIRECT covariance version avoiding the exterior projection:
 Cov(f_x,f_y)−Cov(P_t f_x,P_t f_y)
  =∫_0^{2t} Σ_i ⟨Q_i f_x,Q_i P_s f_y⟩ ds.
With weights centered at x and y, triangle and ℓ² Cauchy bound absolute value by Cβ^-2 t exp(−a d(x,y)+C a² t). Therefore a true spectral sufficient condition for thermal absolute covariance summability (with d_s lattice directions summed) is
  ∫_{0<λ≤1} λ^(−d_s/2)(1+log_+(1/λ))^(d_s/2) dν_f(λ) ≤ Cβ^-2,
plus actual negligible invariant/finite-volume outer mass, using t≈dist²/log dist in dyadic covariance sum. In four dimensions this is H^-1 norm squared with a logarithmic weight; in three spatial dimensions H^-3/4 norm squared with a logarithmic weight; drastically below earlier ballistic H^-d/2. A true source-specific ||P_t f||²≤Cβ^-2 (1+t)^(-d_s/2−ε) would also suffice. The known positive Dirichlet and pair-centered inverse estimates do not imply this negative spectral bound. Free transverse quadratic decay had exponent d_s; a genuine comparison at this new diffusive scale would suffice, but is not performed here.

Exact safe modified observable f_hp=(I−P_t0)^k f for fixed t0 and k≥1 has fully summable original thermal covariance by the same Dirichlet representation: move powers to one leg using selfadjointness, expand (I−P_t0)^{2k−1} into finitely many bounded-time P_s and integrate H for the remaining factor; weighted gradient yields C_k β^-2 e^-c d. Mixed covariance with unfiltered original mark similarly summable. This leaves only true slow-filter pair covariance for original mark; no source identity equates the modified and original observables. Local conditional Poisson on a box/captured update instead satisfies exact H h_B=f−m_B+H_out h_B, exposing unchanged outer projection and boundary term. Not a global Poisson solution. No native slow-band decay or score proved.
