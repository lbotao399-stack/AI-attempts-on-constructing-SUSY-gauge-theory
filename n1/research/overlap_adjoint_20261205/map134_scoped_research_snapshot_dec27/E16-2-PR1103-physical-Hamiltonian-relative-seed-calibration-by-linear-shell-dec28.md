# Candidate actual relative Hamiltonian seed calibration by the exact linear shell

No grade. Same conditional physical hypotheses of First 7e2782608c928f42c08c2967ecef9a8501b63f94 and Ring 4629843c811d36c8e112872260f01e1b62331204. Actual unreflected seed relations from Curl f37f07a161c5b09b9a96e44e9a544a7c2a681d17 §1(2),(3):
qΦ=0, q a_i=p_iΦ, q B_*=C=p_1 a_2−p_2 a_1.
Use their reflected versions in First. All these are fixed physical fields on separated quotient, in original units. Curl(16) and Symmetry §8 give normalized leading coefficients
I_l^{-1}Φ=f_l(S+o(1)),
I_l^{-1}a_i=j_l(J_i+o(1)),
I_l^{-1}B_*=b_l(B+o(1)),
where S=c_1·c_2,J_i=c_i·b,B=b·b and a_i share one scalar j_l by covariance and their exact common current coefficient. All nonzero eventually. Equation/Curl free leading C is C^0=p_1J_2−p_2J_1=c_2·b_1−c_1·b_2, nonzero. Exact derivative normalization I_l^{-1}p I_l=M p in derivative coordinates (Symmetry after (17)) gives I_l^{-1}C=M j_l(C^0+o(1)). Use nonzero complex amplitudes, with common charge phase explicitly carried in both shell coefficients.

Define the two actual normalized variation amplitudes
r_l=M^{1/2} f_l/j_l,   s_l=M^{1/2} j_l/b_l.
From Ring(5), Curl(16), field top sector absence below 7/2 for a_i and below 4 for B_*, one has |r_l|≥c M^{-4ε} and |s_l|≤C M^{4ε} (in fact also |s_l|≥c M^{-4ε}); ε=1/100. No logarithmic or perturbative coefficient assumed.

**Candidate relative calibration:**
s_l/r_l → −2
in the precise Pencil/Hamiltonian free tensor convention C^0=p_1J_2−p_2J_1. This is proved below by a current-sector shell, not by approximating arbitrary higher physical products.

## 1. Exact output sector of the shell

Take Ring shell S_g(B_*,Φ) with linear g=z_1 and the actual separated profiles of (6), m=1. Its output top is w*=4+3−5/2−1=7/2. The target sector has opposite spin 1/2, n=1, charge of J, with the component selected by g=z_1. This physical field sector is precisely the a_2 line (select the corresponding component equivariantly). Indeed any gauge-invariant odd monomial of dimension≤7/2 contains exactly one fermion and one curvature letter: a single color-adjoint fermion and its derivatives have no singlet, three fermions dimension≥9/2. The opposite spin 1/2 comes from the surviving λ, weight 1 from the highest b curvature, so the free type is J_i=c_i·b, once. Opposite Weyl and other curvature dual do not have these simultaneous weights. No lower odd top sector. The actual physical dimension equals the free one under the exact input Spin/field-equation comparison used in First. This is the needed uniqueness, not an assumed numerical fit of the current.

By Ring Lemma1, projected after the actual symmetry intertwining,
S_g(B_*,Φ) = λ_l O(I_l v_l) + exterior error O(|λ_l| M^{-1/2+3ε}),
λ_l=M^{1/2}b_l f_l times the original common opposite-charge phase,
v_l→k J_2 in normalized coordinates.
Here and below equalities refer to the integrated profile and separated tests; scalar terms vanish by parity or are handled by covariance. Since the projected physical output is exactly in the a_2 line, write I_l v_l=γ_l a_2, with γ_l j_l→k. Thus the normalized q of this output is exactly (k+o(1))r_l p_2 S in its leading direction, using q a_2=p_2Φ. No use of a relative error of a generic free Q comparison on a small unknown coefficient.

The varied shell S_g(C,Φ) with the SAME profile has top 4 and normalization
λ'_l=M^{1/2}(M j_l)f_l times the SAME opposite-charge phase.
Hence λ'_l/(M^{1/2}λ_l)=s_l. Its normalized free coefficient tends to k' p_2S as computed next. The target sector projection on w=4 is the one matching q of the previous current component; uniqueness there is not required.

## 2. Relative signs in the two actual shell coefficients

In the free shell K_E=(d_1χ)Q_2 E−(d_2χ)Q_1 E, use the one common propagator from Ring (11):
<Q_δ b(x),c_α(y)>=κ p_δ p_α s^{-1}(x−y),
where c_α=p_α c and κ≠0. A derivative on b at x adds p_i; a receiver derivative on y adds the opposite sign. Integration of the shell kernel (Ring (12)) with p^A on s^{-1} transfers (−1)^{|A|}p^A to the remaining polynomial times g, with one common nonzero constant K from the fundamental solution. This is the same kernel and normalization in both coefficients.

B even: Q_δ B=2 b·Q_δ b. Contract Qb with first c_1 of S=c_1·c_2 with sign +, or second c_2 with sign − (one odd interchange). There is one derivative p_α in the kernel beyond p_δ, so integrate with a minus. At g=z_1 only p_1g survives. Thus H_g(B,S)=−2κK J_2.

C^0=c_2·b_1−c_1·b_2 odd. Only the pieces −c_2·Qb_1+c_1·Qb_2 of Q C contract with S; the other pieces vary c into a boson. The same ordered Wick signs and now two derivatives on the kernel give, at g=z_1,
−2κK(p_1c_2)·c_2 + κK(p_2c_2)·c_1 + κK(p_2c_1)·c_2.
Using p_1c_2=p_2c_1 and odd commutation this is −κK p_2(c_1·c_2)=−κK p_2S. Thus k=−2κK and k'=−κK, both nonzero, with no independently chosen normalizations.

## 3. Ward comparison and ratio

Ring Lemma2 is exact on the separated shell because qΦ=0:
q S_g(B_*,Φ)=−S_g(qB_*,Φ)=−S_g(C,Φ).
This is the actual current Ward with {q,Q_γ}=c d_γ and the integration-by-parts cancellation on g; no coincident operator multiplication. Move the variation from the first shell onto fixed separated exterior tests and back on its local expansion, using the same argument as Ring Lemma3. The two errors at the original field level are ≤C(|λ_l|M^{-1/2+3ε}+|λ'_l|M^{-1+3ε}). Divide by M^{1/2}λ_l and apply I_l^{-1} to the output top 4; Ring(5) costs M^{2ε}. Use fixed finite detecting tests and the exact sector projections. Consequently in normalized output coordinates,
r_l(k+o(1)) p_2S + s_l(k'+o(1))p_2S = O(M^{-1+5ε}(1+|s_l|)),
with any transverse free error retained in the o(1) vector. Evaluating on one fixed nonzero detector of p_2S gives the same scalar equation. Both k,k' nonzero, |r_l|≥M^{-4ε}, |s_l|≤M^{4ε}. Divide by r_l; the right tends to zero, and k'+o(1) stays nonzero, so s_l/r_l is bounded and tends to −k/k'=−2. This proof never multiplies a qualitative free matching error by an uncontrolled pre-existing ratio; the exact relation itself bounds that ratio.

## 4. Consequence for minimum Hamiltonian incoming

After division by the single normalized coefficient r_l, the actual normalized variations of the fixed bilinear seed directions and any fixed derivatives tend to
D S=0,   D J_i=p_i S,   D B=−2C^0=2(p_2J_1−p_1J_2),
with exact p-commutation. This is exactly Hamiltonian H6's formal D on the chosen evaluated products. No need to replace B factors by J pairs. For each fixed H6 primitive at j=c(r) with any allowed h, choose one cluster of the actual normalized S,a_i,B* derivatives in distinct thin profiles. Vary the whole cluster by actual Ward; each term has the one common amplitude M^{1/2}r_l times a convergent normalized vector of the displayed D. The ratios are now bounded. Expansion Theorem2 on source top w−1/2 and all varied products at w, as in the previous J-only incoming lemma, yields distance O(M^{-1+9ε}) of the leading variation to the actual incoming image on the associated grade. Free surviving letters have no connecting propagators, so the limit is the evaluated D product, not unknown physical coincident multiplication. Minimum injectivity of R0 on first cohomology and H6's explicit primitive theorem realize all minimum Hamiltonian incoming classes modulo im δ. Thus the minimum h component supplies no scalar to the physical upper bound except possible r=2,5,7 exceptions; other h'<h at total N=c(r)+2h can still have above-minimum groups. A full next differential on every physical input or above-minimum axis injectivity is not implied. This candidate awaits independent audit of the relative shell signs, uniqueness and normalized error. No grade.
Audit details: with |s_l|≤M^{4ε}, the normalized shell error is O(M^{-1+9ε}); dividing by |r_l|≥M^{-4ε} gives O(M^{-1+13ε})→0. Alternatively keep the factor |s_l/r_l| on the error term and absorb it using nonzero k'. The phase of the opposite charge is the one common factor in BOTH λ and λ' (the shell operator is the same), so it cancels their ratio, as in First §3. The actual exact q identities have no independent phase choice. The free relative sign follows explicitly because in B contraction the first receiving c is adjacent modulo the even b and the second crosses an odd c, while in C contraction the pre-existing odd c sits before Qb and the same two signs occur; one additional derivative on b changes the transferred kernel sign. This is independent of the reflected overall sign κK. The physical unique J-type proof uses the same free field multiplicity equality as Curl and excludes every single-color-letter monomial; the exact projection onto one doublet component is compatible with q lowering n by 1/2 and preserving opposite spin.
Independent 947local mathematical ACCEPT (Dec28) of exact relative shell calibration and its minimum-component H6 consequence, retaining the previously conditional First/Ring/Expansion physical hypotheses. Checked explicitly the ordered C contraction terms −2(p1c2)c2, +(p2c2)c1, +(p2c1)c2 and zero p2²g, hence −p2S; single p1 transfer gives −2J2 in B shell, same κK. Unique w≤3.5 opposite-spin .5, n1 current sector, common opposite-charge phase before division, exact Curl seeds and Ward minus, λ'/(M^.5λ)=s, Ring(5) error M^-1+5ε(1+|s|) and safe division r≥M^-4ε. Reflection conjugates basis consistently. This is an internal independent same-family conditional acceptance, not external model-family review or grade. The narrower J-only result previously independently ACCEPTed by 945scope, and absolute-minimum all-r result independently ACCEPTed by 945scope.