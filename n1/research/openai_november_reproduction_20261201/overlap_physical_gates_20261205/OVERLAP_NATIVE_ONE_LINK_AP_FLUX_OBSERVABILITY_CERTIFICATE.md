# Exact native one-link AP flux observability certificate
2026-12-05. Finite original adjoint overlap with Wilson m0=1 and true AP temporal line. No score change. Extends the previous collective magnetic flux jet obstruction to actual local Haar links at certified volumes, with an independent upper bound on possible uniform observability with growing flux.

## 1. What the finite-field certificate proves

Take the constant fundamental flux k through (1,2) only, same physical AP-compensating Cartan temporal holonomy as OVERLAP_SOFT_FINITE_JET_LOCAL_CERTIFICATE_AND_AP_MAGNETIC_MULTIPLICITY.md. The charged two-dimensional Wilson blocks have flux t=+2k and −2k, and the physical \((p_3,\omega)=(0,0)\) branch is exactly two spin copies each. In the conventional periodic uniform-flux gauge,
\[
 U_1(x,y)=\zeta^{-t N y {\bf1}_{x=N-1}},\quad
 U_2(x,y)=\zeta^{t x},\qquad
 \zeta=e^{2\pi i/N^2}.
\]
The 2D Hermitian Wilson matrix used is the actual \(2N^2\)-dimensional Pauli matrix form
\[
 H_0=\sigma_3\left[I-\sum_{\mu=1,2}
 \bigl((I-\sigma_\mu)T_\mu+(I+\sigma_\mu)T_\mu^\ast\bigr)/2\right] .
\]
This agrees with [Kurokawa–Fujiwara, PRD 67 025015](https://arxiv.org/abs/hep-lat/0206014) Eqs. (1)–(3); its Eq. (21) gives the overlap index on the uniform small-flux regime. Choose the literal physical site \(x=(1,0)\), and E its two spin injections in lattice coordinates. The certificate proves **full** observability, stronger than the source-specific test:
\[
 \operatorname{span}_{\mathbb C}\{E,H_0 E,H_0^2 E,\ldots\}
       =\mathbb C^{2N^2}.
\]
No floating-point spectral cutoff is used. Matrix entries are in \(\mathbb Z[\zeta,1/2]\), \(i=\zeta^{N^2/4}\) for the even N used. For a prime p with \(N^2\mid (p-1)\), specialize \(\zeta\mapsto g^{(p-1)/N^2}\) for a primitive root g. This is a ring homomorphism \(\mathbb Z[\zeta,1/2]\to\mathbb F_p\): primitive N² root annihilates the cyclotomic polynomial since p∤N. A full rank minor mod p (or a full dual block basis below) proves the corresponding original cyclotomic rank over \(\mathbb C\). Positivity is deduced later in the actual complex Hilbert space, never from a finite-field sign.

The checker starts \(V_0=E,W_0=E^T\), advances raw \(R=H_0V_i,\ L=W_iH_0\) after subtracting the current and preceding dual block components, and checks \(\det(LR)\ne0\). It sets \(V_{i+1}=R,\ W_{i+1}=(LR)^{-1}L\), so mutual duality persists. To justify local recurrence exactly by induction: \(H_0V_j\) and \(W_jH_0\) already lie in the three adjacent right/left blocks for j<i, hence older rows annihilate the new residuals by pairing across H_0. Thus only current and prior terms need subtracting. The normalized residual duality guarantees every new block is linearly independent; each V_i remains in the actual site Krylov span. Checker also verifies local cross orthogonality and the new dual identity for every step. Its Float64 arrays hold **exact integers**: each mix/product reduced mod p, and the dense two-column raw dot sum has absolute bound \(2N^2(p-1)^2<2^{53}\) for all listed runs. No approximate SVD.

Certified exact ranks (both charged signs):

| N | fundamental k | prime p | primitive g | spatial sites | exact rank | product determinant digest |
|---:|---:|---:|---:|:---|---:|---:|
| 30 | 1 | 100801 | 11 | (1,0) | 1800 | 63624 |
| 30 | 1 | 101701 | 2 | (1,0) | 1800 | 41964 |
| 32 | 1 | 101377 | 5 | (1,0) | 2048 | 74154 |
| 42 | 2 | 100549 | 2 | (0,0),(1,0) | 3528 | 47674 |
| 66 | 4 | 100189 | 2 | (0,0),(1,0) | 8712 | 9040 |
| 72 | 5 | 103681 | 11 | (1,0) | 10368 | 67030 |
| 78 | 7 | 115597 | 2 | (1,0) | 12168 | 39652 |
| 96 | 1 | 101377 | 5 | (0,0),(1,0) | 18432 | 15572 |

One-site at N=42,k=2 gave only 2646 certified directions and at N=66,k=4 only 6534; these are early block breakdowns, not claimed full ranks or proof of rank-deficiency over \(\mathbb C\). Adding the adjacent site completes the exact certificate in those two cases. Seam site (0,0) alone also has half-dimension block breakdown in selected cases. N=96 one-site first-prime test is not certified, but the two-site certificate holds at the original fixed terminal resolution N/b=32, b=3. Scripts: check_overlap_magnetic_site_full_observability.mjs for independent k=1 one-site replay at N=30/32, and check_overlap_magnetic_one_two_site_flux_table.py for extended exact table.

Every listed anchor has actual collar weight nonzero: the fundamental plaquette angle \(2\pi k/N^2\) is smaller than \(1/120\) in chord (largest among table <0.0073), and the half-angle group midpoint obeys \(\|I-U_p^{1/2}\|<1/240\), making the defining bump overlap strictly positive. All N even; all except the independent backup N=32 also admit genuine b=3 blocking with even retained temporal extent if needed. The local obstruction is to physical bare raw, not lifted top. \(\delta\)-center has physical AP phase compensation and no change of neutral spin structure.

## 2. From site rank to an actual one- or two-link punctured source cap

At the AP compensation and uniform magnetic anchor, the true four-dimensional charged zero space \(L\) lies in \(p_3=\omega=0\), and is C-compatible. There are at least \(8|k|\) actual zero vectors by the above two-dimensional overlap index and spin/charge doubling. Other momentum sectors are gapped away from exact zeros by the perpendicular Wilson sign anticommutator; neutral remains ordinary free AP. Now vary the **one or two original temporal links** at the certified spatial site set, with the same small positive Cartan angle and any spectator x₃,t (chosen within the native cap). In the two-site case replace (P_x) by the sum of the two genuine site projectors. The actual first-order Hermitian Wilson perturbation compressed between the compensated momentum blocks is \(c\,K P_x\), \(c\ne0\) with the \(N^{-2}\) normalization for two spectator directions and the sign of the charge, \(K=i\Gamma\gamma_4\). Forward/backward scalar increments cancel at effective ω=0. Other momentum couplings do not enter the first derivative between these branch vectors because the unperturbed sign functional calculus is block diagonal. K commutes with site projection, anticommutes with \(H_0,\Gamma\) in this branch, and preserves L; Γ preserves L as well.

The sign derivative times K is the genuine positive operator
\[
 d\operatorname{sgn}(H_0)[K P_x] K
  =2\int_0^\infty e^{-s|H_0|}
       (P_+ P_x P_++P_-P_xP_-)\,e^{-s|H_0|}\,ds .
\]
Comes from the exact off-sign divided difference \(2/(|\lambda_i|+|\lambda_j|)\) and K exchanging the signs. Kernel of the Gram would have site observation zero for each sign component and every s, hence for every \(H_0^r\) by differentiation at s=0 in each sign. The actual certified full site rank proves strict positivity on the entire Wilson Hilbert space, in particular on L, and it also holds in each spin copy. Thus the compressed overlap variation on L is invertible (multiplying by Γ,K contributes unitary restrictions), with c of either charge immaterial to rank. Exact high Schur now shows all true charged overlap zeros lift linearly on this literal one- or two-link Cartan curve. For each sufficiently small nonzero angle both charge blocks and the complete AP D are invertible. This derivative is local in actual link Haar coordinates; it is not the previous collective uniform holonomy shift.

Temporal one-link Cartan variation leaves the **neutral** operator exactly free AP and every literal spatial F12/F13 clover unchanged. For actual original nonzero separated sampled p=0 reflected magnetic smears, the rational filtered arc gamma coefficient proves the nonzero neutral contraction (see exact arc note; equivalently take its known nonzero reflected phase). If a continuum test does not sample a given coarse finite N at all, no statement about its zero row is made; the test uses the actual sampled rows at that finite N. Thus the actual signed bare-Pf soft raw is \(n_\eta(h)=p_D(h) J_{\eta,\mathrm{neutral}}\) on this Cartan line, with nonzero real \(J_{\eta,\mathrm{neutral}}\) at the fixed literal marks. It is nonzero on punctured local Cartan angles, hence analyticity gives positive actual absolute raw Haar mass on the full respective native link cap. This closes the missing local punctured response, not just a collective coordinate. The origin is a true source normalization zero, not a selected badly responding artificial reader.

On the full SU(2) link cap (arbitrary directions), the true filtered two-row raw has vanishing order at least \(m=\dim L/2\ge4k\) at the center, **one stronger** than the generic two-row rank-deficiency bound. Indeed the anchor's actual literal rows are neutral, and remain neutral under \(R_\eta\) there, so low effective attachments vanish at zero angle. The exact skew Schur low block is O(h); high direct term is divisible to order m by its Pf. Low two-row term gains two orders from the attached rows on top of the complementary low Pf order \(m-1\). The smooth fixed rational filter is analytic at the exact zeros and does not lower this order; across a general cap its derivative is retained and contributes to those O(h) attachments. On the actual Cartan line, p_D precisely has order m due the invertible lifted derivative and its neutral J is nonzero. Therefore local real signed absolute-source conditional jets of degree ≤27 cannot be assumed universally nonzero (using the certified single-site N=78,k=7 case) even with a uniform Wilson donor gap and completely cold plaquettes. This is physical bare Pf/source; a positive terminal contact may remove exact zeros of top Pf and must not be treated as the same denominator.

## 3. Which uniform consequences follow and which do not

At each **fixed certified N**, one full-rank Krylov minor is a nonzero real analytic (indeed Laurent polynomial in exact phase coordinates) function of the 2D magnetic links. Thus full site rank persists on an open neighborhood, and its failure is a measure-zero analytic set in the connected local Cartan chart. The actual 2D flux index is unchanged within a connected admissible flux chart; repeat the same AP-compensated embedding. For each fixed anchor the local lift and punctured raw conclusion apply whenever the literal neutral coefficient remains nonzero. This is not a statement about probability of four-dimensional ambient magnetic-repeat exteriors, nor a quantitative lower on the Gram uniform in N.

In fact a **uniform lower bound across growing flux k is impossible for any fixed finite number of observed sites**, even if their Grams were all full rank. Let d≥2|k| be the dimension of one irreducible charged physical 2D zero space, r the total observation rank per sign (r=2 for one spin site). Choose a unit vector in this zero space annihilating the linear conditions \(P_{\rm sites}P_\pm |H_0|^j v=0\) for \(0\le j\le m_0\), where \(2r(m_0+1)<d\). This is dimension counting, not an assumed nodal structure. Uniform admissibility gives positive hard Wilson donor gap \([g,M]\) for \(|H_0|\), independent of k,N within the collar. Map this interval to [-1,1] and choose a fixed Bernstein ellipse with leftmost real part ≥g/2 in the original variable. The analytic function \(e^{-s\lambda}\) has sup ≤\(e^{-gs/2}\) there. Its degree-\(m_0\) Chebyshev approximation, obtained by Cauchy integrating the Laurent variable, has uniform remainder ≤\(C\rho^{-m_0}e^{-gs/2}\) for a fixed \(\rho>1\); the polynomial part is **exactly invisible** for this v. Integrating the square observation in the positive Gram gives
\[
  \lambda_{\min}(\text{site Gram restricted to physical zero space})
    \ \le\ C\rho^{-2m_0}\le C e^{-c|k|/r}.
\]
This upper estimate applies whether or not the rank is full. The actual single-/fixed-number temporal-link lift includes in addition the exact \(N^{-2}\) spectator factor, while Γ,K preserve the kernel unitarily. Thus even arbitrarily many future exact rank successes could not justify a uniform inverse conditioning/lift slew across growing magnetic multiplicity; any jet floor must include quantitative source and derivative scales. Conversely the **degree** of the exact collective jet obstruction was already unbounded; unbounded-degree local obstruction would need local nonzero punctured certs for an unbounded series, which the present finite table does not establish. No score or ambient inference.
