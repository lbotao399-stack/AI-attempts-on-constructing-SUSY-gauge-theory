# Exact covariant difference form of the literal degree-one breaking

Status: source-level mathematical result, independent exact free-group, integer Gaussian and dyadic SU(2) checks. No native replay, full nonlinear Ward restoration, physical renormalization or score claim. Remainder bounds on regulator/cutoff do not assume a physical mass gap.

## 1. Actual raw Wilson force and sign of fermion response

Use the literal Paper.Step24.breaking, Paper.Supervariation.response, Paper.Variation.linkForce and Step24.wilsonFamily, with the original chosen smooth fixed microscopic c0 having a constant positive plateau. At points where all involved raw plaquettes are strictly on that plateau, log derivative of cutoff is zero. For arbitrary non-plateau smooth cutoff this term must instead be kept (not covered by the exact force formula below). The literal fermion site x corresponds to raw fineSite z=2x+1. Define F_{rho sigma}(z)=actual vector Tr(sigma_a plaquette(z,rho,sigma))/(2i), for any raw site. It is real in the Pauli basis and antisymmetric in rho,sigma.

Write R_mu for covariant forward raw shift of a color adjoint:
$$
 R_\mu F(z)=Ad(U_\mu(z))F(z+e_\mu),\quad
 R_\mu^{-1}F(z)=Ad(U_\mu(z-e_\mu)^{-1})F(z-e_\mu).
$$
Define raw δ_mu^+=R_mu−1 and δ_mu^−=1−R_mu^-1. For the actual positively oriented raw mu link at z, the incident plaquette at z with mu,nu ordering has left-turn derivative of ReTr equal ReTr(i sigma_a P) = −2 F_{mu nu,a}(z). Its opposite-face partner at z−e_nu contains the inverse of the turned link: differentiation of inverse gives −U_mu(z)^−1 i sigma_a, cyclic trace gives +2 times F transported by U_nu(z−e_nu)^−1 to z. Wilson sum uses one orientation rho<sigma; ReTr inverse equal means the convenient mu,nu orientation is legitimate for each incident face. Thus, EXACTLY on plateau,
$$
 logSlope_{\mu,a}(z)=-\beta \sum_{\nu\ne\mu}(\delta_\nu^- F_{\mu\nu})(z)_a.
$$
No gauge-field derivative applied to fermion operator in this degree-one part. It multiplies turnField on the right with original minus response sign.

For the gluino shift, using literal skew M=C D_U and paper's slopeForm_s(M)=−sum_q M_sq λ_q (Paper.Ward substitution proof), gluinoShift=−β/2 F γρ γσ C. Their product uses C²=−1, and the overall response minus gives +β/2 F γρ γσ D_U λ. In particular no unaccounted transpose or chirality sign. Define S_mu actual literal AP covariant **fermion** one-step translation along doubled link; T_mu the same covariant shift without AP sign. The source current at x−e_mu uses the periodic raw generator label, not a seam sign. Therefore its backward value is exactly (R_mu^-2 F)(z) contracted with γρ γσ γμ T_mu^-1 λ(x): transport both factors along same doubled link and use adjoint orthogonality. For any actual U on plateau the homogeneous degree-one part is precisely
$$
\begin{aligned}
 X_1/\beta={}&\sum_{\mu,\nu}(\delta_\nu^-F_{\mu\nu})\cdot\gamma_\mu\lambda\\
 &+\frac12\sum_{\rho,\sigma}F_{\rho\sigma}\cdot\gamma_\rho\gamma_\sigma D_U\lambda\\
 &-\frac14\sum_{\rho,\sigma,\mu}\left[
 F_{\rho\sigma}\cdot\gamma_\rho\gamma_\sigma\gamma_\mu\lambda
 -(R_\mu^{-2}F_{\rho\sigma})\cdot\gamma_\rho\gamma_\sigma\gamma_\mu T_\mu^{-1}\lambda
 \right].
\end{aligned}
$$
All F at z, fermions at x after translations; dot contracts actual color. At beta=0 this is understood as the polynomial coefficient identity before multiplying beta, no literal division by zero. Raw shift length is half the fermion shift. Gauge force is the first raw link actually used by Step24, not the other half of the doubled link. Nonlinear covariance here is exact, no coordinate smoothness assumed.

## 2. Exact finite Wilson flat moment and second differences

At flat use commuting shifts on infinite lattice; H=Gamma(−1+sum L_i+sum gamma_i D_i), L_i=1−(T_i+T_i^*)/2, D_i=(T_i−T_i^*)/2. As in ACTUAL_ANCHORED_FIERZ, H²=1+2 sum_{i<j} L_iL_j so ||H||≤13 and slack norm ≤255/256. The exact binomial series in YM.CF.Operator.Series gives D_flat=(1−Gamma)/2+Gamma P(H). Each kth polynomial term has range≤2k+1 and exponentially bounded operator norm via slack. Multiplying by number of slots in that range proves absolutely summable exponential **row entry** kernel on infinite lattice. H constant sum H0=−Gamma; right endpoint first moment H_R^i=Gamma gamma_i; slack constant 255/256 and first moment zero (anticommutator of H0,H_R). The scalar binomial sum at slack constant is16. Therefore the infinite translation kernel d(r) of D_flat obeys exact zeroth and first moments
$$
 \sum_r d(r)=0,\qquad \sum_r r_i d(r)=\gamma_i/2.
$$
Absolute convergence justifies full series differentiation in translation moment, not truncation.

For actual flat finite AP torus the commuting AP shifts S_i form a representation of integer translation group with S_i^N=−I, and all polynomials in the infinite shifts map to the actual finite operator. The full absolutely l1-convergent kernel sum maps continuously to operators because shifts unitary; finite band series is same. Thus D_flat finite=Σ_r d(r) S_1^{r1}...S_4^{r4} EXACT, not an infinite computation ignoring AP wraps.

For either commuting or actual noncommuting covariant shifts read products in fixed increasing axis order. Write Δ_i=S_i−1 and
$$
 D^\#_U=\sum_r d(r) S_1^{r_1}\cdots S_4^{r_4}
       =\tfrac12\sum_i\gamma_i\Delta_i+\mathcal R_{2,U}.
$$
The equality follows from same moment sums; R2 is an exact ordered sum of terms with two finite differences, possibly separated by finite shift words. For signed integer k, let h_k(S) satisfy S^k−1=Δ h_k(S): for k≥0 use sum_{j=0}^{k−1}S^j, for k<0 use −sum_{j=1}^{−k}S^{-j}. Then S^k−1−kΔ factors Δ² times Laurent polynomial of absolute coefficient sum≤|k|(|k|+1)/2, by summing the one-dimensional telescoping identity (negative uses sum_{j=1}^{−k}sum_{l=1}^j S^{-l}). For multiple axes use noncommuting prefix telescoping product−1=Σ_i(prefix before i)(S_i^{r_i}−1), subtract Σ_i r_iΔ_i, and expand prefix−1 likewise. This yields single-axis Δ² and ordered two-axis products; no commutation assumed. Total coefficient cost≤C(1+|r|)^2, shift-word lengths O(|r|), absorbed by exponential d(r). At flat D# exactly D; R2 is exact flat second-difference remainder on AP torus.

For actual U regular, on single measured weak raw chart at x with halo radius R, D_U−D# has weighted row bound C(eps+exp(−cR)). Proof: compare D_U to flat in same chart by exact projector series. In kth term the path support radius2k+1 and local raw chord δ_k≤C(2k+3)^2 eps by axial path swaps, doubled-link adjoint chord factor bounded by native literal adjoint_near. Both actual and flat Wilson regulator bands give slack norm ρ=511/512. Compress differing factors to known support and telescope H S^k: norm difference ≤C δ_k(ρ^k+kρ^(k−1)) for that row, and polynomial slot count/weight are summable. Terms exceeding patch or cut radius controlled separately by actual uniform series tails. D#−D_flat similarly compares canonical ordered path of length |r| to flat on common chart; within patch telescoping unitary links gives C|r|(1+|r|)^2 eps, outside patch uniform weighted kernel tail. This gives claimed actual weighted row estimate E_U:=D_U−D#, no physical inverse or quantum smoothness. For weak nonflat, D_U=½ sum γΔ+R2,U+E_U. Both terms actual same cut; no replacement gauge law.

## 3. Exact nonabelian Bianchi defect on the raw lattice

For distinct axes 1,2,3, let P_{abc} be transporter along monotone axis path abc from z to opposite cube corner. Ratios of successive paths in the cycle 123→213→231→321→312→132→123 telescope exactly. Their explicit ordered product is:
 P12(z),
 U2(z) P13(z+e2) U2(z)^−1,
 P23(z),
 U3(z) P21(z+e3) U3(z)^−1,
 P31(z),
 U1(z) P32(z+e1) U1(z)^−1.
Each ratio cancels common prefix/suffix path exactly. Product=1 without small-field approximation. The independent free-group checker reduces all six factors and full product. For raw plaquette operator chords≤eps≤1 each factor is 1+A_i, ||A_i||≤eps. Exact product implies norm of sum A_i ≤Σ_{k=2}^6 choose(6,k) eps^k≤57 eps². The Pauli component functional has norm≤1 (trace divided by2); its value on inverse SU2 flips sign, on conjugate transforms by adjoint. Therefore the actual covariant Bianchi defect
$$
 B_{\rho\sigma\mu}=\delta_\mu^+F_{\rho\sigma}
                 +\delta_\rho^+F_{\sigma\mu}
                 +\delta_\sigma^+F_{\mu\rho}
$$
has color Euclidean norm≤57 sqrt3 eps² uniformly at each raw cube in weak patch. No exact zero assumed nonlinearly. This relation with basepoint z is for actual one-step raw plaquette transports, not doubled fermion gauge loop. At linearization all links U=1 and F'=f=d^+ A alternating curl, B'=0 exactly.

## 4. Full exact covariant rearrangement and AP seam

Set b_mu^−=1−S_mu^-1. The literal current product difference splits into (1−R_mu^-2)F times lambda plus R_mu^-2 F times b_mu^−lambda, and the explicit seam defect below. In one direction identities Δ_mu−b_mu^−=S_mu^-1 Δ_mu² and 1−R_mu^-2=2δ_mu^−−(δ_mu^−)^2 hold exactly. Clifford gives
 gammaρ gammaσ gammaμ = gamma_[ρσμ] + δρσ gammaμ − δρμ gammaσ+δσμ gammaρ,
with gamma_[...] fully antisym. Contract antisymmetric F: vector part of Σ δ_mu^− Fρσ gammaγγ is 2 Σρμ δ_mu^− Fρμ gammaρ, cancels exact gauge force. Remaining antisymmetric triple uses δ^−=δ^+−R^-1(δ^+)² and Σ δ^+ F γ_[...]=(1/3)Σ B γ_[...]. Thus the full **nonlinear degree-one exact remainder** on plateau is
$$
\begin{aligned}
 X_1/\beta={}&
 \tfrac12\sum_{\rho,\sigma}F_{\rho\sigma}\cdot\gamma_\rho\gamma_\sigma\mathcal R_{2,U}\lambda\\
 &+\tfrac14\sum_{\rho,\sigma,\mu} F_{\rho\sigma}\cdot\gamma_\rho\gamma_\sigma\gamma_\mu S_\mu^{-1}\Delta_\mu^2\lambda\\
 &+\tfrac14\sum_{\rho,\sigma,\mu}[(1-R_\mu^{-2})F_{\rho\sigma}]\cdot\gamma_\rho\gamma_\sigma\gamma_\mu b_\mu^-\lambda\\
 &+\tfrac14\sum_{\rho,\sigma,\mu}[(\delta_\mu^-)^2F_{\rho\sigma}]\cdot\gamma_\rho\gamma_\sigma\gamma_\mu\lambda\\
 &+\tfrac12\sum_{\rho,\sigma,\mu}[R_\mu^{-1}(\delta_\mu^+)^2F_{\rho\sigma}]\cdot\gamma_{[\rho\sigma\mu]}\lambda\\
 &+\tfrac14\sum_{\rho,\sigma,\mu}(R_\mu^{-2}F_{\rho\sigma})\cdot\gamma_\rho\gamma_\sigma\gamma_\mu (T_\mu^{-1}-S_\mu^{-1})\lambda\\
 &-\tfrac16\sum_{\rho,\sigma,\mu}B_{\rho\sigma\mu}\cdot\gamma_{[\rho\sigma\mu]}\lambda\\
 &+\tfrac12\sum_{\rho,\sigma}F_{\rho\sigma}\cdot\gamma_\rho\gamma_\sigma E_U\lambda .
\end{aligned}
$$
Same literal spin/color order and coefficient β, F at raw z, λ at fermion x, no unverified sign convention. The sixth term is actual AP seam mismatch: original current had forward/backward label without AP factor, whereas D uses seam sign. It is EXACT on whole torus and vanishes only when backward link is not across the cut (or actual smearing supported strictly inside centered chart). The literal general Schwartz tests have tails, and one needs actual polynomially bounded renormalized correlation tails to remove it; do not silently discard for every finite torus.

At linear order in gauge potential A, F→f, raw R→ordinary periodic shifts, fermion S→flat AP shifts, E_U contribution zero (F already first order), B=0 by ordinary discrete Bianchi, leaving exactly the first six terms. First five bulk terms all have at least two total lattice differences: two fermion, mixed first gauge and fermion, two raw gauge; doubled vs single raw spacing correctly encoded by factor2. Independent verify_linear_breaking_difference.py checks complete exact Gaussian integer numerator identity in two separate parts, N2 actual D=(1+W/sqrt13)/2 (H²=13) and N4 purely algebraic rearrangement with arbitrary D response; 6528 site/spin/numerator cases. Independent verify_covariant_breaking.py uses dyadic SU(2) quaternions in actual i Pauli convention (cross sign minus), tests all six exact cube word factors, every direct oriented differentiated Wilson link force, current transport, Bianchi triple contraction and complete covariant linear-in-λ remainder on N2,4 (2176 site/spin cases). Its arbitrary D response isolates algebra independently of analytic D# error estimate; no claim numerical actual nonflat D reconstructed by this checker.

On weak patch ||F|| bounded by eps (or sqrt3 eps by individual component norm), and E_U exponential row estimate gives last two terms total anchored coefficient ≤C β(eps²+eps exp(−cR)). This is not automatically small on deep Carousel: beta temp²=exp(2(log log beta)^2) grows, although subpolynomial. The genuinely nonlinear cubic X3 remains separately handled in previous notes.

## 5. Actual low transfer for fermion differences, missing gauge transfer

Peaks.Pave.Scale (see ACTUAL_LOW_CUBIC_TRANSPORT) is actual weighted row bound for retained K/Y with 0,1,2 covariant fine differences (D.length+2≤j; original j≥4). Thus on eligible profile it controls rows by C L^-3/2, C L^-5/2, C L^-7/2 respectively, weight (1+distance/L)^m. For the exact ordered R2 terms, move intervening covariant shift words past differences to group two retained row differences, paying explicit commutators. Each elementary interchange between different directions is multiplication by plaquette adjoint chord (including AP sign, scalar commuting); inverse orientations by same unitary norm. Number of transpositions bounded polynomial in |r|. On weak measured patch the commutator costs C eps times bounded residual row L^-3/2, and exact exponential d(r) moments absorb polynomial shifts and weight. Outside known patch keep tail and actual repair/mask contributions. Hence R2 acting on actual matched low rows has leading C L^-7/2 plus C(eps+tail)L^-3/2 error. This proves an actual fermion two-difference gain in that channel. Multiplying by F carries its actual raw coefficient, not a proved canonical gauge-strength L^-2 gain. A fixed coarse hit may cost L^4 fine sites; even this leading fermion term alone can have prefactor β eps L^{1/2} after that sum unless actual gauge operator scaling supplies the needed matching. Mixed gauge/fermion and pure gauge second differences need the actual conditional gauge derivative/transport on same measure (not the outgoing gauge-only m_t^4 attenuation or an assumed deterministic soft map). Nonlinear βeps² residual, physical Z, higher source/contact normalization and remaining changed-mask channels are still required. No smooth quantum-field assumption, physical mass gap or cumulative Ward claim.

Native pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
