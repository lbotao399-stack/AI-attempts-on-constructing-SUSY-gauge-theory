# Volume-uniform complete clover-current source bounds

28 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, /root/physical_current. Original Wilson–Majorana B08/C14; Issue 149, task cliff40-15; input 201720ebb3bd51c92b7aa53740ef96082a27a7e5, continuing PR 166. This is a new analytic bound; distinct internal AI review is recorded separately. It is not a physical Ward-mass estimate or a score change.

## 1. Exact original fields and the new bounds

Use the original complete Wilson matrix, thermal signs, four-leaf clover, current, source rows and oriented source polynomial of the pinned current theorem [1]. In this note, as in [1], K means Re D_W(0), the positive full kinetic form. It is not the anti-Hermitian operator called K in the earlier local Ward identity [2]. Thus

\[
 K=\frac12\sum_{\mu=0}^3(T_\mu-1)^\dagger(T_\mu-1),\qquad
 \langle\psi,K\psi\rangle=\frac12\sum_{x,\mu}|(T_\mu\psi)(x)-\psi(x)|^2.
 \tag{1}
\]

All 12N^4 original coordinates are present. The fifth eigenvalue of this full K, ordered increasingly with multiplicity, is the existing lambda_5(K). Because K has four identical spinor copies of a real color/site form, it equals that form's second eigenvalue. All statements below are on the full fields; eigenvalue counting removes no physical coordinate.

Let q be a positive integer, and let F contain q complete local four-spinor currents S_mu(x), allowing repeated sites and directions, with every one of the 4q output tags. Keep the original complete exterior norm

\[
 \|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2,\qquad
 w_m(U)=\frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}C},\qquad t\ge0.
 \tag{2}
\]

The sum contains every output subset. Odd coefficients vanish by fermion parity; all odd tags remain in the source algebra. For every compact gauge field and N at least 3, the new full-field form inequality is

\[
 \boxed{F^\dagger F\le2304qK+
 \min\!\left\{\frac{288q}{N^4},\;9216q\lambda_5(K)\right\}I.}
 \tag{3}
\]

It gives, for every positive m,

\[
 \boxed{\frac{\|P_m(U)\|_t}{w_m(U)}\le
 \left(1+2304qt+\frac{288qt}{N^4m}\right)^2
 (1+11520qt)^{2q-2}.}
 \tag{4}
\]

The denominator in (4) is positive at positive mass. The same bound holds after the original gauge integration and division by Z_N(m,beta,0). The coefficient of the possible second-order mass pole has the volume factor N^(-8). The original exact kernel-saturating configuration in [1, equation (18)] has

\[
 \lim_{m\to0}m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
 =\frac{4096}{625N^8},\qquad |I|=4,
 \tag{5}
\]

so neither the pole order nor this volume power can be improved for arbitrary compact fields without extra hypotheses.

For the integrated bound, the separately authored eleven-link supplier [6] proves the following explicit conditional-density bound in every original absolute coordinate-minor law:

\[
 \frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3.
 \tag{6}
\]

The original density constant M(g) is not redefined. The sharper displayed constant and the eleven-link inverse-moment theorem are imported from /root; the volume-uniform geometry and complete-current applications here are authored by /root/physical_current. For every N at least 3, g positive and m nonnegative,

\[
\boxed{\begin{aligned}
 &\frac{\displaystyle\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}
 {Z_N(m,\beta,0)}\\
 &\le(1+11520qt)^{2q-2}
 \left[1+\left[\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{11}
 \left\{3(746496q)t+3(746496q)^2t^2\right\}\right].
\end{aligned}}
\tag{7}
\]

For fixed g, q and t, the right side is independent of N and of nonnegative m. This strengthens the N^5 factor and the M(g)^216 moment price in [1, equation (25)]. No divisibility assumption on N is needed for (7). Section 6 gives the original signed negative-mass version. Section 7 retains the entire additional compatible source family and all mixed coefficients.

## 2. A scalar torus inequality on the full covariant field

For an auxiliary real periodic function phi on the N^4 torus, Fourier inversion and Cauchy–Schwarz give

\[
\begin{aligned}
 |\phi(x)-\phi(y)|^2
 &\le\left[\frac1{N^4}\sum_{k\ne0}
 \frac{|e^{2\pi i k\cdot x/N}-e^{2\pi i k\cdot y/N}|^2}
 {4\sum_\mu\sin^2(\pi k_\mu/N)}\right]
 \sum_{z,\mu}|\phi(z+\mu)-\phi(z)|^2\\
 &\le4\sum_{z,\mu}|\phi(z+\mu)-\phi(z)|^2.
\end{aligned}
\tag{8}
\]

Here k runs through one centered integer representative for every torus frequency. The zero term is absent only from this scalar difference identity; it is not removed from the original fields or action. The bracket is the usual exact electrical-resistance expression, whose required numerical bound follows directly as follows. Put M=floor(N/2) only in this scalar calculation. Since sin(pi j/N) is at least 2j/N for 0<=j<=N/2,

\[
\begin{aligned}
 \frac1{N^4}\sum_{k\ne0}
 \frac{|e^{2\pi i k\cdot x/N}-e^{2\pi i k\cdot y/N}|^2}
 {4\sum_\mu\sin^2(\pi k_\mu/N)}
 &\le\frac1{4N^2}\sum_{k\ne0}|k|^{-2}\\
 &\le\frac1{4N^2}\sum_{j=1}^{M}
 \frac{(2j+1)^4-(2j-1)^4}{j^2}\\
 &=\frac{32M(M+1)+16\sum_{j=1}^{M}j^{-1}}{4N^2}\\
 &\le\frac{8M^2+12M}{N^2}
 \le2+\frac6N\le4.
\end{aligned}
\tag{9}
\]

For an even period the outer shell is overcounted, which preserves the inequality. The shell identity is (2j+1)^4-(2j-1)^4=64j^3+16j.

Apply (8) to phi(x)=|psi(x)|, the norm of the complete local spinor/color vector. Every original covariant shift, including the thermal seam sign, is unitary. The reverse triangle inequality therefore bounds the scalar energy by 2<psi,K psi>. Some site has norm at most ||psi||/N^2, and some site has norm at least that value. Consequently, for every x,

\[
 \frac{\|\psi\|}{N^2}-\sqrt{8\langle\psi,K\psi\rangle}
 \le |\psi(x)|\le
 \frac{\|\psi\|}{N^2}+\sqrt{8\langle\psi,K\psi\rangle}.
 \tag{10}
\]

Squaring the upper bound with (a+b)^2<=2a^2+2b^2 proves the full-field evaluation estimate

\[
 \boxed{|\psi(x)|^2\le\frac{2}{N^4}\|\psi\|^2+
 16\langle\psi,K\psi\rangle.}
 \tag{11}
\]

The antiperiodic physical field itself has not been replaced by a periodic field. Its norm is periodic, which is exactly what permits the scalar estimate.

## 3. The clover estimate with one fewer volume power

Take two real orthonormal color/site kinetic eigenfields for the two lowest color/site eigenvalues. Every real unit combination has norm one and kinetic energy at most lambda_5(K). If

\[
 \lambda_5(K)\le\frac1{32N^4},
 \tag{12}
\]

the lower bound (10) makes the smaller singular value of their two-column value matrix at every site at least 1/(2N^2).

For each of the two fields, transport around an original elementary plaquette and apply Cauchy–Schwarz to its four edge errors. The squared holonomy error is at most 8 lambda_5(K). Summing the two errors gives at most 16 lambda_5(K). The two potentially nonzero squared singular values of Ad(U_p)-I are both

\[
 4\left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right].
 \tag{13}
\]

Any two-dimensional real color subspace has at least one unit direction perpendicular to the rotation axis. Together with the preceding lower singular value this implies, on (12),

\[
 1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2
 \le16N^4\lambda_5(K).
 \tag{14}
\]

When (12) fails, its left side is at most one, which is at most 32N^4 lambda_5(K). Thus for every compact gauge field,

\[
 \boxed{1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2
 \le32N^4\lambda_5(K).}
 \tag{15}
\]

Both center values are retained. No restriction to a smooth gauge set is imposed.

The original four-leaf clover has F_(rho sigma)=(1/8)sum_p(U_p-U_p^(-1)), with T_a=-i sigma_a/2. The exact quaternion normalization and Cauchy–Schwarz across all four leaves give

\[
 \sum_a|F_{\rho\sigma}^a(x)|^2
 \le\sum_{p\in\mathrm{clover}_{\rho\sigma}(x)}
 \left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right]
 \le\min\{4,128N^4\lambda_5(K)\}.
 \tag{16}
\]

All six curvature planes and complete spinor matrices remain in

\[
 S_\mu(x)=\sum_{\rho<\sigma,a}
 F_{\rho\sigma}^a(x)\gamma^{\rho\sigma}\gamma_\mu\lambda^a(x).
 \tag{17}
\]

Every displayed Clifford matrix is unitary. Cauchy–Schwarz over the six planes proves, for the complete local row matrix,

\[
 \|F_i(U)\|^2\le\min\{144,4608N^4\lambda_5(K)\}.
 \tag{18}
\]

Apply (11) to each of the q rows before summing. The coefficient of K is at most 16 times 144q. The scalar coefficient is twice the sum of the row norms squared divided by N^4, and is at most both 288q/N^4 and 9216q lambda_5(K). This proves (3). In particular it does not assert the false stronger statement F^dagger F<=constant K on the full compact domain.

## 4. Every source factor in the full determinant

At positive mass the original charge/chirality compatibility and the full accretive determinant comparison of [1, equations (15)–(16)] give

\[
 \frac{\|P_m(U)\|_t}{w_m(U)}
 \le\left[\frac{\det(K+mI+tF^\dagger F)}{\det(K+mI)}\right]^{1/2}.
 \tag{19}
\]

The complete current uses output charge -C and output chirality -gamma_5. This is the original source convention, not a spinor restriction. No matrices are assumed to commute.

The positive matrix (K+mI)^(-1/2) F^dagger F (K+mI)^(-1/2) has rank at most 4q. Equation (3) bounds its four largest eigenvalues by

\[
 2304q+\frac{288q}{N^4m}.
 \tag{20}
\]

For the fifth and every later eigenvalue, full-matrix eigenvalue monotonicity gives

\[
 2304q+\frac{9216q\lambda_5(K)}{\lambda_j(K)+m}
 \le11520q,\qquad j\ge5.
 \tag{21}
\]

The increasing kinetic eigenvalues correspond to the decreasing inverse eigenvalues. All four possibly exceptional factors and all remaining factors are multiplied in (19), proving (4). This is an estimate on the complete determinant, not a reduced determinant.

## 5. Two inverse moments with eleven comparison links

The density theorem [6, equations (1)–(6)] applies to every original absolute coordinate-minor law, including the absolute vacuum law at signed mass. This law is used only to estimate absolute integrals. Its normalizer is integral e^(-S_W/g^2)|w_m|, never a replacement for Z_N. The theorem applies the exact degree-eight Legendre reproduction identity to the original quartic link polynomial and then takes its absolute value. It assumes no positivity of the polynomial. Exteriors whose conditional normalizer is zero have zero marginal measure. Therefore, conditionally on all other original links,

\[
 \frac{d\mu_{|w_m|}(U_{\rm link}\mid U_{\rm exterior})}{dU_{\rm link}}
 \le\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3.
 \tag{22}
\]

At each current insertion use the supplier's eight-vertex spatial cube with its specified eleven comparison edges. All original physical links, including the twelfth cube edge, remain in K and in the action. The comparison graph embeds at every site for N at least 3, including odd periods. Write lambda_(min,i) for the supplier's smallest eigenvalue of this entire graph at insertion i. Its subscript is not an index in the full-lattice eigenvalue list.

For every complete spinor/color field,

\[
 |\psi(x_i)|^2\le\|\psi|_{\mathrm{graph}_i}\|^2
 \le\frac{\langle\psi,K_{\mathrm{graph}_i}\psi\rangle}
 {\lambda_{\min,i}}
 \le\frac{\langle\psi,K\psi\rangle}{\lambda_{\min,i}}.
 \tag{23}
\]

The form K_graph contains exactly the supplier's eleven nonnegative edge squares for this comparison. Consequently,

\[
 \|F K^{-1}F^\dagger\|
 \le144\sum_{i=1}^{q}\lambda_{\min,i}^{-1}.
 \tag{24}
\]

Neither disjointness nor independence of these graphs is required. The sum is over current rows, not over a volume partition. The full inverse exists almost everywhere: a kernel field of K is parallel on every edge, while a single positive graph form forces it to vanish on that graph and then on the connected full lattice. The supplier proves graph positivity almost surely. No source coefficient is defined by an inverse on its exceptional set.

The exact graph probability bound is Pr(lambda_min<=epsilon)<=min{1,(5184 epsilon)^3}. Applying the supplier's conditional eleven-link density bound and weighted convexity to (24) gives, under the original positive law or the absolute signed-mass vacuum law,

\[
\boxed{
 \mathbb E\|F K^{-1}F^\dagger\|^j
 \le\left[\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{11}
 \frac3{3-j}(746496q)^j,
 \qquad j=1,2.}
 \tag{25}
\]

Here 5184 times 144=746496. Both moments exist because 3 exceeds 2, independently of q. Their use in a square gives exactly 2 times 3/2=3 for the linear term and 3/(3-2)=3 for the quadratic term in (7).

The first four factors in (19) are also bounded by 1+t||F K^(-1)F^dagger||, since (K+mI)^(-1)<=K^(-1). Keep the remaining complete factors bounded by (21), expand the square of this first factor, and apply (25). This proves (7) at positive mass. At zero mass use continuity of the complete finite polynomial, compact domination at each finite lattice, and the strictly positive original thermal Z_N(0,beta,0). Thus (7) includes all kernel-saturating coefficients without evaluating a background inverse there.

## 6. The original signed negative-mass tube

Keep the previously established all-minor parameters and assumptions [4,5]:

\[
\begin{gathered}
 0<g\le1,\quad 0<u\le\frac{g^2}{146279772979200},\quad
 \eta=N^4e^{-1/(1016064u^2)},\quad b=m+u,\\
 3\mid N,\quad N\ge36,\quad N>2\lceil u^{-1/2}\rceil+2,
 \quad\eta\le\tfrac14,\quad -u<m\le0.
\end{gathered}
\tag{26}
\]

The inherited physical mass cap follows. The good event is G={K>uI}. On G the original Pfaffian has positive orientation and

\[
 K+mI\ge\frac buK.
 \tag{27}
\]

Thus (21) is replaced by 11520q u/b; the first four factors are bounded by 1+t(u/b)||F K^(-1)F^dagger||. The original signed denominator is kept. The all-minor theorem gives

\[
 \frac{\int_G e^{-\beta S_W/4}w_m}{Z_N}\le
 \frac{1-\eta}{1-2\eta},\qquad
 \frac{\int e^{-\beta S_W/4}|w_m|}{Z_N}\le\frac1{1-2\eta}.
 \tag{28}
\]

Apply the first inequality only to the constant term of the square, and the second inequality together with the absolute-law moments (25) to its remaining terms. On the complement of G, retain the full polynomial coefficient identity and every coordinate minor from [4, equations (5)–(7)]. The deterministic row bound is still ||F||^2<=144q. The triangle inequality for the entire exterior norm then proves

\[
\boxed{\begin{aligned}
 &\frac{\displaystyle\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU}{Z_N(m,\beta,0)}\\
 &\le\frac{(1+11520qt\,u/b)^{2q-2}}{1-2\eta}
 \left[1-\eta+\left[\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{11}\left\{
 3(746496q)t\frac ub+
 3(746496q)^2t^2\frac{u^2}{b^2}\right\}\right]\\
 &\quad+\frac\eta{1-2\eta}
 \sum_{k=0}^{2q}\binom{4q}{2k}\binom{12N^4}{2k}
 \left(\frac{144qt}{b}\right)^k.
\end{aligned}}
\tag{29}
\]

The bad-set sum retains all source degrees and every coordinate minor. Its empty term is also present, so at t=0 the right side is exactly 1/(1-2eta). No inverse, accretive comparison or density substitution is applied to a physical zero crossing.

Take u=g_N^2/146279772979200 and g_N^2=K_0/log N. On the full interval

\[
 -\frac{g_N^2}{292559545958400}\le m\le0,
 \tag{30}
\]

u/b is at most two. For fixed q and t, the first term of (29) has at most the explicit (log N)^33 growth from the eleventh power of (6); the finite bad-set sum tends to zero faster than every fixed inverse power of N. This follows directly from

\[
 \eta=N^4\exp\!\left[-\frac{146279772979200^2}
 {1016064K_0^2}(\log N)^2\right]
 \tag{31}
\]

and the finite binomial powers. Formula (29) replaces the reflected-mass factor ((1+|m|)/(1+m))^(6N^4) in the previous current theorem on this proved tube. It does not place the actual tuned mass inside the tube.

## 7. The entire additional source family remains

Keep the original compatible additional row matrix F_raw, its even number r of output tags, its nonnegative radius s and every mixed current/raw coefficient, with the original source-count convention from [1, sections 6–7]. The original two-radius norm gives weight t to current tags and s to additional tags.

For any L at least 2 dividing N with p_L=L^3(3L-4)>2+r/2, retain the exact complete weighted row budget of [1, equation (27)]

\[
 B_F=\sum_{\mathrm{cubes}}
 (t\,b_{\mathrm{current},\mathrm{cube}}+
 s\,b_{\mathrm{raw},\mathrm{cube}}).
 \tag{32}
\]

Every original row and every gauge-dependent transport remains in this budget. The original full determinant factorization and (21) give, at nonnegative mass,

\[
\boxed{\begin{aligned}
 &\frac{\displaystyle\int e^{-\beta S_W/4}\|P_m(U)\|_{t,s}\,dU}{Z_N}\le
 (1+11520qt)^{2q-2}\\
 &\quad\times\left[1+\left[\frac{e\pi^2\,1995^3}{4096}\left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{4(L-1)L^3}
 \sum_{j=1}^{2+r/2}\binom{2+r/2}{j}
 (1024L^6B_F)^j\frac{p_L}{p_L-j}\right].
\end{aligned}}
\tag{33}
\]

On the signed tube (26) the complete version is

\[
\boxed{\begin{aligned}
 &\frac{\displaystyle\int e^{-\beta S_W/4}\|P_m(U)\|_{t,s}\,dU}{Z_N}\\
 &\le\frac{(1+11520qt\,u/b)^{2q-2}}{1-2\eta}
 \left[1-\eta+\left[\frac{e\pi^2\,1995^3}{4096}\left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{4(L-1)L^3}
 \sum_{j=1}^{2+r/2}\binom{2+r/2}{j}
 \left(1024L^6B_F\frac ub\right)^j\frac{p_L}{p_L-j}\right]\\
 &\quad+\frac\eta{1-2\eta}
 \sum_{k=0}^{2q+r/2}\binom{4q+r}{2k}\binom{12N^4}{2k}
 \left[\frac{144qt+s\sup_U\|F_{\rm raw}(U)\|^2}{b}\right]^k.
\end{aligned}}
\tag{34}
\]

To prove the good term, factor the full determinant after adding the positive current Gram. The remaining inverse is no larger than the original positive inverse. The current part contributes the fourth power inside the square root, the additional part contributes all r remaining factors. Bound their product by the full power 2+r/2 of one plus the sum of the two weighted kinetic Grams, and apply the original cube-budget moments. On G use (27), and use the absolute signed-mass law from section 5. For the bad term apply the exact coordinate-minor identity to the complete weighted row matrix with rows multiplied by sqrt(t) or sqrt(s); its norm squared is bounded by the displayed sum. This proves (34) with all mixed source coefficients, including kernel saturation.

For fixed real current weights, replace q in all Gram and moment constants by the sum of their squares; the exponents and output counts continue to use q. The physical fine-current factor a^(-7/2)/g therefore multiplies those constants by exactly a^(-7)g^(-2). General prescribed real linear smearings retain the corresponding sum of squared absolute-coefficient sums, as in [1]. These factors are not absorbed into (7) or (29).

## 8. Scope and immutable dependencies

The new statements are the full-field form bound (3), its N-independent current Gram tail, the sharp N^(-8) volume price in the possible second-order pole, the fixed two-moment price from overlapping eleven-link graphs, and the complete signed negative-tube estimates (29) and (34). They hold for the actual original compact gauge law and all declared source coefficients.

They do not prove a lower bound for the physical Ward determinant, a signed Ward numerator cancellation, N times the physical mass residual tending to zero, actual critical-domain inclusion, or full physical-resolution C14. In particular the physical current weights must remain explicit. The earlier necessary visibility estimate places a polynomially visible separated channel at m no greater than -g_N^2/146279772979200 plus the explicit log N/N remainder. The interval (30) reaches only half that negative magnitude. It therefore cannot establish the required critical trajectory. No scientific completion or score increase is claimed.

The verifier checks exact finite identities and fixtures relevant to the new proof. The all-field, all-period statements follow from the analytic arguments above. Internal AI review is distinct from authorship and is not external human refereeing or formal verification.

References 1–5 are read at the exact input 201720ebb3bd51c92b7aa53740ef96082a27a7e5. Reference 6 is the separately authored concurrent supplier, frozen by its byte hash. The adjacent source registry records every dependency.

1. [Uniform clover-current theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_integrated_kinetic_20261128/physical_current/uniform_clover_current_bound.md), especially equations (15)–(28): complete source norm, charge compatibility, determinant comparison, kernel-saturation normalization, source budgets and previous moments.
2. [Original current and full Ward identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/stage30_20261124/wilson/ward/current_and_ward.md), equations (1)–(10): original fields, thermal signs, clover and physical normalization.
3. [Original conditional densities and full sources](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md), sections 1–3: M(g), auxiliary cube inverse moments and full kinetic comparison.
4. [Direct negative source domain](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_integrated_kinetic_20261128/normalization/direct_negative_source_domain.md), equations (5)–(7): all-coordinate source expansion and original signed good/bad normalization.
5. [Integrated kinetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_integrated_kinetic_20261128/averaging/integrated_kinetic_comparison.md), sections 1–2: tunable threshold, all-minor bad-set estimate and the unchanged signed denominator.

6. [Eleven-link absolute-minor moments](../local_moments/eleven_link_absolute_minor_moments.md), authored separately by /root: original quartic-minor conditional density, the complete local graph, its Haar inverse moments and their transfer to the original absolute laws.
