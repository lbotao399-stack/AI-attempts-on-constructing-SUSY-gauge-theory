# Actual original real two-sea pressure: polynomial-height entropy curvature reduction

Exact packet38 (#1790, main4f09814db59708457bc4fed099cb21d7f19f01a0): U13/U13-actual-bare-shifted-high-pressure-uniform-physical-two-sea-source-dec30.md (Git dc407363a1b7d9c4ecd1f1892a115beff4db4e1a); B1/U1-851-actual-unguarded-native-moderate-density-and-shifted-pressure-annulus-dec30.md, §1 (4),(5) and explicit complementary local inverse n_h bound7a19. Same actual original fixed physical period, positive prescribed m=aρ, larger actual M=aκ/β, exact #1963 and scalar b2. This sharpens the unguarded real pressure residual only; low center and balanced near-zero remain.

Let H=D†D, t_h=(1−h)/(m²+(1−m²)h), Δ=M²−m²>0. The actual full log likelihood between the two positive physical seas is
   ell=(1/4) Σ_h log(1+Δ t_h).
Here sum over every complex eigenvalue with multiplicity. Exact derivative b2 and original compensated comparison partition in packet38 §3 give
   D(π_m || π_M)= E_m Σ_h [Δ t_h−log(1+Δ t_h)]/4 + O(1).       (1)
Every curvature contribution is nonnegative, unlike a signed Taylor coefficient. Packet38 actual own-sea high-shift concentration removes the smooth high likelihood correlated with the low law, but its missing linear trace center cannot simply be matched to b2.

Set ε>0 fixed small, H0=β^{-4+ε} (SQUARED native height), and native moderate t_N=β^{-1/2+o(1)} with H0≪t_N. Use the ACTUAL original unguarded count bounds
   E_m n_h≤C_d V_N h²    (t_N≤h≤1),
   E_m n_h≤C_d V_N (m²+h) β^{o(1)}    (0≤h<t_N),
where the second is the independent physical local inverse trace7a19 explicitly cited in B1 packet38, not a proof-guard spectral count. Since m²≪H0, on every dyadic ring [h,2h] above H0, t_c≤C/h. The elementary 0≤u−log(1+u)≤u²/2 gives ring-curvature bounds
   C Δ² E_m n_(2h)/h².
For h≥t_N their sum ≤C_d Δ² V_N (1+|log t_N|). For H0≤h<t_N the bound is C_d Δ² V_N β^{o(1)}/h; the geometric ring sum is ≤C_d Δ² V_N β^{o(1)}/H0. Because V_N≈a^-4 at fixed physical d and Δ≤C a²/β², this gives
   E_m Σ_{h≥H0} [Δ t_h−log(1+Δ t_h)]/4
   ≤ C_d [β^-4 log β + β^{-ε+o(1)}] = o(1).                  (2)
Endpoint ring width and repeated heights included by the monotone count. No arbitrary projection read proposed; positivity and pointwise spectral identity suffice. In particular
   D(π_m || π_M)=
     E_m Σ_{h<H0} [Δ t_h−log(1+Δ t_h)]/4 + O(1).             (3)
This is stronger than splitting at the packet38 smooth shift λ² or moderate t_N, but H0 is still vastly larger than a², so does NOT control the physical balanced low scale. It separates the extensive linear UV center from the entropy curvature: even a large positive moderate trace center is harmless for (2), but the ultrasoft curvature can still carry arbitrary pressure.

An exact further identity explains what would be needed for a weighted comparison, without inferring it from old-sea moments. For h≥H0 define t'_h=(1−h)/(M²+(1−M²)h) and R=(1/4)Σ_{h≥H0}[log(1+Δ t_h)−Δ t'_h]≥0, R≤C Δ² Σ_{h≥H0}h^-2. Replace only that annulus in the new likelihood by its LOWER linearization, i.e. define tilde L=exp(ell−R). Then
   E_m |tilde L−exp ell| / E_m exp ell = E_M(1−e^-R)≤ E_M R.
Thus if the same physical unguarded counts are independently established in the NEW larger sea, the same ring argument gives o(1) normalized relative L1 error, using a real positive integrated likelihood and no independence. We have only cited old-sea counts here; an enlarged signed disk partition bound alone does not prove the new-sea local count. Even if supplied this replaces an annulus by a RANDOM linear trace, not its center, so further correlation/concentration of that trace and the ultrasoft remainder are still needed for a relative pressure bound. Cannot transfer an arbitrary source-weighted raw leakage using this argument. No low rank or U1 grade claim.
