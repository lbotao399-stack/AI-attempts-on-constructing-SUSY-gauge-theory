# Exact conditional integration of the raw gauge curvature-square probe, not the full marked fit

## 1. Original conditional probability and terminal bra

Primary immutable inputs: Stationary overlap_occupied_stationary_dec24.md, blob be6db9289afcec35ad04616a858153b785a437dd §1; Mixed Density overlap_mixed_density_dec25.md, blob d9614d156fe8705e2ec60d5159c7d216ebeb1789 §2(3); Integrand overlap_occupied_integrand_dec24.md, blob 2d7533f6e81eb64d8a9b608248764072445d4367 §1; Repair overlap_occupied_repair_dec24.md, blob 675aca93ccc4f06c717cfcd21657901feff34368 §§1–3; Fields overlap_fields_all_dimensions_dec25.md, blob 62a24320746e84e9a011578754baed6f9886bbbd §1(4), Lemma2 proof. These are the same primary statements as the unexpanded scalar/wave evaluator. No new lattice or refit.

Hold actual fine links V and the predictor/choice record for the normalized bond draw. Write q_b=Q_b(V) and N_b=U_b q_b^{-1} for each positive coarse bond. The product conditional law in Density(3) is independent central noise
\[
 d\mu_\tau(n)=Z_\tau^{-1}e^{-\tau(1-\operatorname{Re}n)}dn,\quad
 \tau=\beta_{s+1}\kappa_{\rm noise}.
\]
Quaternion norm is the fundamental chord. The statement is before integrating any additional choice likelihood depending on the output U. For the actual normalized sequential bond innovation (Stationary §1), draw the predictor record conditional on V first; unused subsequently drawn repair frames/instructions are integrated with their actual normalized probability. If a different held record includes an output-dependent choice likelihood, it must be retained as a multiplier, rather than asserted to be independent. No conditioning on a passed coarse repair or guard.

Let W_f(V) be any actual fine source ket independent of the future draw. Chain substitution and the wave factor in Integrand §1 preserve the canonical centered bra on EVERY ket. Therefore for a raw, scalar gauge-only probe A(U) at this output, terminated immediately by that bra, the conditional expectation of the complete marked expression is exactly
\[
 \langle {\rm bra}_s, A(U)\,{\cal T}_{s,\xi}(U,V)W_f(V)\rangle
 = A(U)\langle {\rm bra}_{s+1},W_f(V)\rangle.
\]
The terminal scalar multiplication is not a projection onto a repaired reference wedge. All actual fine source coefficients and scalar terms in W_f are retained undivided. The output may have arbitrary curvature; no expansion of the stationary graph, no p0 inverse. Thus conditional integration of this ONE raw probe can be done exactly independently of fermionic transfer, even with arbitrary already-formed fine marks. This does not compute the paired reference scalar at fixed output or the regenerated physical singleton fit. It is a genuine component of the original joint scalar source law, not the full physical field.

## 2. Exact noise moments, all positive finite stiffness

Use \(n=x_0+x_i e_i\), where \(e_i e_j=-\delta_{ij}+\epsilon_{ijk}e_k\), and x lies on the unit sphere S³. In Haar probability its scalar coordinate has density (2/pi)sqrt(1-x0²) on [-1,1]. Define
\[
 m=E_\tau x_0=1+\partial_\tau\log Z_\tau,\quad
 v=E_\tau x_0^2=Z_\tau''/Z_\tau+2Z_\tau'/Z_\tau+1,\quad
 b=(4v-1)/3.
\]
Then \(E n=m\,1\), \(E xx^T=D=\operatorname{diag}(v,(1-v)/3,(1-v)/3,(1-v)/3)\). Isotropy gives the offdiagonal zeros exactly. Equivalently \(b I_3=E\operatorname{Ad}_n\) the spin-one central Fourier coefficient (character \(4x_0²-1\)). No selected stiffness value needed.

Positive series without signed cancellations: put C(t)=e^t Z_t=sum_{j>=0} (t²/4)^j/(j!(j+1)!). Then m=C'/C, v=C''/C. Each differentiated series is nonnegative for t>=0, including t=0 by continuity. For derivative order k=0,1,2 the j-th nonzero term is \(u_j^{(k)}=(2j)_{\underline k}t^{2j-k}/(4^j j!(j+1)!)\). At t>0 the successive ratio after sufficiently large j is
\[
 \frac{u_{j+1}^{(k)}}{u_j^{(k)}}=
 \frac{t^2}{4(j+1)(j+2)}
 \prod_{a=0}^{k-1}\frac{2j+2-a}{2j-a}.
\]
It decreases in j for j>=1 where denominator is defined. Geometric tail after first omitted term using its next ratio <1 yields a certified enclosure, with positive divisions. For an actual interval of t, evaluate positive numerators and C by endpoint monotonicity; at t=0 use m=0,v=1/4,b=0. Large t can use scaled series relative to one maximal term. No arbitrary numeric fixture interpreted as original beta.

## 3. Exact raw plaquette trace, variance and nonflat curvature

For an elementary simple plaquette p (four distinct coarse positive bonds, some inverted), identify predictor product q_p and let a_p=Re q_p. In the quaternion product defining U_p, move the deterministic factors past each independent N or N^{-1}; central symmetric noise gives independent conjugates of the same law. Consequently \(U_p\) has the distribution of \(N_1N_2N_3N_4 q_p\). By representation multiplication,
\[
 E\operatorname{Re}U_p=m^4 a_p,\qquad
 E(\operatorname{Re}U_p)^2=\frac{1+b^4(4a_p^2-1)}4.
\]
In particular actual raw price \(s(U_p)=1-\operatorname{Re}U_p\) has conditional mean \(1-m^4a_p\) and
\[
 {\rm Var}(s(U_p)\mid V,\xi)=\frac{1-b^4}4+(b^4-m^8)a_p^2.
\]
The formula is exact for every predictor curvature, including nonflat q_p and arbitrary other links. Uniform strict finite-stiffness conditional lower bound: conditional on the other three noises, the last U_p has density at least \(c_\tau=e^{-2\tau}/Z_\tau>0\) relative to Haar, even after multiplication and inversion. For every real number h, E[(Re U_p-h)^2|others]>=c_tau E_H[(x0-h)^2]>=c_tau/4. Minimize h and average, yielding Var>=c_tau/4. A tighter uniform bound is the minimum of the displayed affine function at a_p²=0,1. This is about the actual coarse raw price; if the finest unmarked probability has nonnegative p0, the unconditional variance on the original auxiliary history is at least this same value by total variance, with the actual frozen tau at that stage. In particular the conditional gauge innovation is genuinely nontrivial without any selected target numerical value. This is NOT a lower bound for a centered/renormalized local physical field.

For the Lie-valued plaquette vector \(\mathbf u_p=\operatorname{Im}U_p\),
\[
 E\mathbf u_p=m^4\operatorname{Im}q_p,\qquad
 E|\mathbf u_p|^2=\frac{3+b^4}4-b^4a_p^2.
\]
The exact formula includes both the deterministic nonflat predictor and the independent noise part. The raw gauge square requires shared-link cross terms; using product of these first means whenever plaquettes share a link would be wrong.

## 4. Full same-root clover Gram conditional on predictor

Fields §1 Lemma2 proof uses the clover
\[
 F_{\mu\nu}(o)=\frac18\sum_{\epsilon,\epsilon'=\pm1}
 \epsilon\epsilon'(U_{\epsilon\epsilon'}-U_{\epsilon\epsilon'}^{-1})
 =\frac14\sum_{\epsilon,\epsilon'}\epsilon\epsilon'\,
 \operatorname{Im}U_{\epsilon\epsilon'}.
\]
The last expression identifies the skew matrix with its quaternion imaginary vector. If color coordinates use a differently normalized Lie basis, apply its identical deterministic linear conversion on all terms before constructing the physical stencil; no phase or normalization change.

Each of the 24 based oriented plaquette loops at o is multilinear in the four positive bond quaternions; reverse edges are quaternion conjugation, a real linear involution. Distinct loops in this set have either one common unoriented bond or none (the period is above the stencil diameter); identical loops have four. Different axis-plane loops never share two bonds: both based radial bonds specify their plane and quadrant uniquely, and their outer bonds cannot coincide in different planes. In the same plane two distinct neighboring quadrants share precisely a radial bond, opposite quadrants none. These facts refer to the six chosen ordered axes mu<nu, not a duplicated orientation list.

For disjoint p,q the exact cross dot is \(m^8\,\mathrm{Im}(q_p)\cdot\mathrm{Im}(q_q)\). For one common positive bond e use the ORIGINAL noise quaternion n=U_e q_e^{-1}. Holding n, average the other six independent noises, each first moment m. Let \(L_p,L_q\) be the real 3x4 linear maps taking n to the imaginary parts of the original predictor loop products with the single shared positive bond replaced by n q_e; its reversed occurrence is conjugated. Then
\[
 E[\mathbf u_p\cdot\mathbf u_q]=m^6\operatorname{Tr}(L_p D L_q^T).
\]
There is no derivative of q_e here, no independent noise for a repeated physical bond, and the shared link orientation is fixed by the actual loop words. Diagonal p=q uses §3. Thus the exact raw clover Gram
\[
 E[F_{\mu\nu}\cdot F_{\rho\sigma}\mid V,\xi]=
 \frac1{16}\sum_{p\in\mu\nu,\ q\in\rho\sigma}\operatorname{sgn}(p)\operatorname{sgn}(q)\, C_{pq}
\]
has a finite evaluation on just 24 loop products, scalar m,v,b and 3x4 maps. In particular any literal complex highest self-dual \(O= \sum_a(F_{++}^a)^2\) is a fixed **bilinear** contraction of this Gram in its stated raw chiral conventions (do not insert complex conjugation). This computes the original unmasked gauge-square coordinate for an actual held fine V and predictor record, arbitrary nonflat; convolution with its exact profile is linear. For a finite set of gauge-only raw probes the more general exact algorithm substitutes each U_e=n_e q_e first, expands quaternion products, and integrates each n_e using its polynomial moments once. Repeated edges are not treated as independent.

## 5. Controlled locality of the repair/guard comparison

At a specified finite bond stencil B, P(||N_e-1||>=delta) <=exp(-tau delta²/2)/Z_tau for each edge. A sharper valid bound, from restricting the normalizing integral to the Haar chord ball delta/2, is
\[
 {\mathbb P}(\max_{e\in B}\|N_e-1\|\ge\delta)
 \le |B|\frac{e^{-3\tau\delta^2/8}}{\mu_H(\|n-1\|\le\delta/2)}.
\]
Clamp the bounds at one. For 0<delta<=2 the ball measure is (\theta-\sin(2\theta)/2)/pi, \theta=2 arcsin(delta/4). Triangle by unitary multiplication gives \(\|U_p-q_p\|\le4\delta\) for every plaquette whose edges are in B. Consequently if all relevant predictor plaquettes obey \(\|1-q_p\|\le t_{\rm rep}-4\delta\), Repair §1 leaves the specified raw coarse links unchanged except on this explicitly bounded probability event. Fine weak charts and discrepancy threshold in Repair §3 can additionally guarantee identity of the compatible clipping on a fixed enlarged stencil, using its actual C_L(t+t'') inequality; require the given threshold and all fine flag tests separately. Neither condition is automatic for an arbitrary held fine V.

If two bounded raw gauge observables A and A_* agree on that event's complement (e.g. evaluation on raw versus repaired coarse clover on the specified stencil), then the conditional difference is bounded by \((\|A\|_\infty+\|A_*\|_\infty)\mathbb P(\text{event})\). A literal indicator with documented sufficient guard condition can use the analogous one-norm bound. Do not equate this with every original marked support predicate: fine good flags, record likelihoods, and unrelated repair/frame dependencies must actually be held or separately paid. For raw clover \(|F|\le1\) in quaternion norm, hence \(|F_{++}|^2\le(\sum_p |c_p|)^2\) for its declared component coefficients c_p. This supplies a finite quantitative slice error without replacing actual repair everywhere by identity.

## Scope

The formula is exact for the original normalized noise draw and a raw terminal gauge-only probe plus any fine source ket. It integrates an actual nonflat finite-dimensional part of the original joint source; all predictor dependence remains explicit. The genuine remaining physical qO work includes the original transported independent O and Y singleton profiles, gauge-dependent E/T2 mixing and scalar/contact counterterms, and where the output is not terminated in the canonical bra the full curved frame/exterior substitution. No calculation here proves a numerical selected-state ratio, a renormalized phi0, or an E12 score. In particular the strict raw conditional gauge variation is not a lower bound for the surviving quantum coefficient or an NP flat remainder.

## 6. Exact constant-curvature compact read of the conditional raw gauge column

This is a read in the **coarse predictor argument** q, not an assertion that the actual fine stationary predictor has already been evaluated on a given fine radial stencil. It is useful because the original Fields(3) top curvature reading uses exactly radial potentials. Choose one fixed quaternion unit e and real constant antisymmetric B, with
\[
 q_{y,\mu}(t)=\exp(t\,y^\rho B_{\rho\mu}e/2).
\]
All are in the same Cartan; this suffices for the color-scalar quadratic read by polarization and constant-color symmetry, since its invariant rank-two color tensor is δ_ab. In this test each incident radial edge is exactly one, and each based plaquette p has \(q_p=\exp(\epsilon\epsilon' t B_{\mu\nu}e)\). Set \(x_p=\epsilon\epsilon' t B_{\mu\nu}\). If p shares an edge with a different clover loop q, that edge is incident on the base. Depending on the given walk it appears first or last and in a positive or negative orientation. The shared random n = x0+vec n can therefore be placed at the first or last position in the otherwise deterministic q_p, with exponent sign \(\alpha_p=\pm1\). On imaginary parts the exact linear map is
\[
 L_p n=x_0 e\sin x_p+\alpha_p\cos x_p\,\mathbf n
       +\alpha_p\eta_p\sin x_p\,(\mathbf n\times e),
 \qquad \eta_p=+1\text{ first},\ -1\text{ last}.
\]
For any shared radial edge the underlying outward direction is fixed; when p starts by following it, \(\alpha_p\eta_p\) equals its outward sign, and when p ends by reversing it, the same equality holds. Hence \(\alpha_p\alpha_q\eta_p\eta_q=1\). Put d=(1-v)/3. The shared dot (after integrating six nonshared noises) is exactly
\[
 C_{pq}=m^6[(v+2d)\sin x_p\sin x_q
                   +3d\alpha_p\alpha_q\cos x_p\cos x_q].
\]

Write a,b for planes (unrelated to the spin-one number b in §2), and \(u_a=\sin(tB_a)\). Then the sign-weighted same-root clover Gram is explicitly:
\[
\begin{aligned}
 G_{aa}&=c_0+r_0 u_a^2,\quad
 c_0=\frac{3(1-b^4)}{16}-\frac32 m^6 d,\qquad
 r_0=\frac{b^4+m^8}4+\frac{m^6(v+5d)}2,\\
 G_{ab}&=r_1 u_a u_b,\quad r_1=\frac{m^6(v+2d)+m^8}2,
 &&a\ne b\text{ sharing one axis},\\
 G_{ab}&=r_2 u_a u_b,\quad r_2=m^8,
 &&a,b\text{ complementary axes}.
\end{aligned}
\]
To verify the diagonal numerator use four identical loops, eight ordered adjacent pairs with opposite orientation weights and equal shared-edge direction, and four ordered opposite pairs with disjoint edges and equal orientation weights. The identical term is \((3+b^4)/4-b^4\cos^2(t B_a)\). The signed adjacent term is \(m^6[(v+2d)u_a^2-3d(1-u_a^2)]\). The opposite term is \(m^8 u_a^2\). Divide their total by 16. Distinct planes sharing one axis have eight shared and eight disjoint pairs, with the shared cosine term summing to zero when either noncommon-axis quadrant sign is flipped. The signed sine terms are all equal. Complementary planes have sixteen disjoint pairs. This proves every entry and retains actual clover sign/orientation. In the noiseless limiting law m,v,b→1, d→0, all r_j→1 and c0→0. At τ=0, all r_j=0 and c0=3/16. For a highest null polarization c_a (sum c_a²=0), the flat scalar c0 cancels identically in the bilinear O. In general the three r_j differ; replacing the entire curvature-square transport by one scalar damping factor would be false.

For the original radial two-curvature derivative at zero, this formula gives the exact conditional raw read coefficient r_j multiplying each ordinary color-pair component B_a B_b, with the original Taylor polarization convention; it does not multiply by an extra power of the testing parameter. Applied to a highest gauge O, it supplies the raw **predictor-coordinate** finite numerical top map before the actual fine-predictor chain, marked good indicator and compact reconstitution. These are not renormalization constants. It is strictly more than a flat identity fixture, giving the entire quadratic dependence on a controlled nonflat branch; no independent t, β or source normalization is fitted here.

### Strict anisotropy and weak-noise expansion

For every finite τ>0, \(0<m<1\), \(v<1\), \(d>0\), \(v\ge m^2\) and \(0<b<1\). In particular b>0 follows coefficientwise from \(4C''-C\): its degree 2j coefficient relative to that of C is \(2(2j+1)/(j+2)-1\), zero for j=0 and positive for j>0. Also b=v-d. Consequently
\[
 r_1-r_2=\tfrac12m^6(v+2d-m^2)\ge m^6d>0.
\]
And
\[
 r_0-r_1=\tfrac14(b^4-m^8)+\tfrac32m^6d\ge\tfrac12m^6d>0.
\]
Indeed if b≥m² this is immediate, otherwise \(m^8-b^4=(m²-b)(m^6+m^4b+m²b²+b³)\le4m^6d\) since \(m²-b\le v-b=d\). Thus the conditional quadratic raw map is **strictly nonscalar at every positive finite actual fitted noise stiffness**, without knowing its value. This statement concerns the output of the actual auxiliary noise draw, before the rest of the physical source matching.

For large τ one can exhibit the first relative effect of the noise without an arbitrary numerical choice. Set \(u=\tau(1-x_0)\). Its density is proportional to \(e^{-u}u^{1/2}\sqrt{1-u/(2\tau)}\,1_{[0,2\tau]}\). On [0,τ] the square root differs from one by at most u/(2τ); on [τ,infinity) both moments up to order two have exponentially small tail bounded by \(C(1+\tau)^3e^{-\tau}\) after increasing C. Thus the normalizing and first two moment integrals differ from their Γ(3/2) limits by O(1/τ). In particular \(E u=3/2+O(1/\tau)\), \(E u^2=15/4+O(1/\tau)\). This gives
\[
 m=1-\frac{3}{2\tau}+O(\tau^{-2}),\quad
 v=1-\frac3\tau+O(\tau^{-2}),\quad
 d=\frac1\tau+O(\tau^{-2}),\quad b=1-\frac4\tau+O(\tau^{-2}).
\]
Substitution in the exact formula yields
\[
 r_0=1-\frac{21}{2\tau}+O(\tau^{-2}),\quad
 r_1=1-\frac{11}{\tau}+O(\tau^{-2}),\quad
 r_2=1-\frac{12}{\tau}+O(\tau^{-2}).
\]
This is a robust actual conditional **raw** one-step shape effect at weak noise. It must not be summed as a physical anomalous dimension across histories or substituted for the complete numerical Columns read: fine conditional evolution, field/profile restoration, gauge-loop coefficients and the foreground spin/gauge distribution remain.

## 7. General predictor loop simplification and exact first-jet-only top chain

The shared-link formula has an invariant simplification at arbitrary Q, not just Cartan. Gauge transform the eight incident positive/negative predictor bonds at o to the identity, with root gauge fixed at one, by choosing the gauges of its eight distinct immediate neighbors. The normalized independent noise law is unchanged under this transformation (each innovation is conjugated at its source), and each based predictor loop q_p is unchanged as a quaternion at root. Any shared edge of two distinct based clover loops is one of these eight radial bonds. After the transformation it is therefore first or last and appears as n or n^{-1}, with all nonshared predictor factors multiplying to the full original q_p. Write q_p=a_p+w_p, scalar plus imaginary vector; no commuting-color hypothesis. Its shared-noise imaginary vector map is
\[
 L_p n=x_0w_p+\alpha_p a_p\mathbf n+\alpha_p\eta_p(\mathbf n\times w_p).
\]
The tensor identities \(E(\mathbf n\cdot(\mathbf n\times w))=0\) and \(E[(\mathbf n\times w_p)\cdot(\mathbf n\times w_q)]=2d\,w_p\cdot w_q\) follow from \(E n_i n_j=d\delta_{ij}\). The x0-vector cross terms vanish. Thus for every pair of distinct loops sharing one bond
\[
 C_{pq}=m^6[(v+2d)w_p\cdot w_q+3d\alpha_p\alpha_q a_p a_q].
\]
The sign \(\alpha_p\alpha_q\) is fixed by the original ordered loop orientations; no remaining predictor frame dependence. Diagonal and disjoint expressions in §§3–4 are unchanged. This removes the need even for 3x4 maps in the same-root Gram. It is valid for arbitrary nonflat held q, including large arcs. The proof is a gauge transformation of the conditional noise integral, not a change of the fine physical measure or fixing gauge in the construction.

For a regular branch on which q_p(0)=1 at the flat fine links, write \(W_p(B)= (d/dt)_{t=0}\operatorname{Im}Q_p(V(t;B))\), using the actual original fine radial potential and the SAME predictor record. The unit quaternion constraint implies \(a_p(t)=1-\frac12t^2|W_p|^2+O(t^3)\), \(w_p(t)=t W_p+O(t^2)\). No second nonlinear derivative of Q occurs in the quadratic gauge-scalar response. The diagonal coefficient of t² is \(b^4|W_p|^2\); the disjoint coefficient is \(m^8 W_p\cdot W_q\); the shared coefficient is
\[
 m^6[(v+2d)W_p\cdot W_q-\tfrac32 d\alpha_p\alpha_q(|W_p|^2+|W_q|^2)].
\]
The exact top read for the unmasked raw clover square is the sign-weighted sum divided by 16, then polarized as in Fields(3). It is now explicitly a finite function of **only the actual first derivative of the fine predictor loop**, on each regular predictor branch. Full raw highest spin-two polarization has zero identity constant at q_p=1 by §6 and zero linear term for every predictor perturbation by the same formulas. Consequently, for normalized smooth finite predictor-choice likelihoods near flat, derivatives of those likelihoods in this highest top read drop out: product rule terms multiply the zero constant/linear term. Only the literal flat choice mixture of the displayed first-jet quadratic form remains. For possible changing hard branch predicates or flat singular choices this ordinary Taylor argument is not permission to forget likelihoods; the actual prescribed short good branch must first supply these derivatives, or an explicit signed grouped replacement is needed. The original stationary mean derivative estimates are inverse direction; GaugeRows overlap_gauge_rows_dec25.md blob dfb7646472768599e21d88fb0d9a6865e7f97a21 §6 expressly does not identify its model rooted predictor with the actual November row. Do not use that result to fill W_p automatically.

This reduces the specifically raw curvature-square, canonical terminal-bra top read to the original local forward predictor's first loop derivative and flat probability law. In particular the literal Q first derivative is the only remaining nontrivial gauge-map input in this component, not a nonlinear stationary/repair second derivative. It still does not include the independently held physical singleton inverse map, original below-bare good indicators, all marked source/profile terms, or the physical lower Y spinful read.

## 8. Exclusive physical gauge-square isotypic block: explicit conditional invertibility

One useful comparison with the original O highest source is available already in predictor coordinates. Choose the three oriented complementary-plane pairs \(A_i,B_i\), where \(B_i\) includes the sign from Hodge star. Let \(L_i=A_i+B_i,\ R_i=A_i-B_i\). These are unscaled self-dual/anti-self-dual curvature coordinates (inserting the same predetermined factor in both definitions leaves the matrix below unchanged). At degree two in constant radial tests the full traceless diagonal E block \(L_i^2-\frac13\sum_j L_j^2\) and its mirror R transform by
\[
 {\cal M}_E=\frac12
 \begin{pmatrix}r_0+r_2&r_0-r_2\\r_0-r_2&r_0+r_2\end{pmatrix}.
\]
Indeed the same-plane squares each receive r0 and the complementary mixed term receives r2, while the identity c0 cancels in each traceless difference. For distinct i,j, every one of the four plane pairs in \(L_i L_j\) or \(R_i R_j\) shares an axis, so the offdiagonal T2 block is exactly \(r_1 I\) on both copies. Neither produces a new mixed-chirality output at this degree. This is the exclusive original full gauge isotypic block of the conditional raw read (two copies of E⊕T2, 10 real tensor directions; the representation count itself is independent of the source fit).

By the strict inequalities in §6, this explicit factor on the original gauge-square block is invertible for every τ>0. The inverse on the E copies has eigenvalues \(1/r_0,1/r_2\), and on T2 is \(1/r_1\), so its operator norm in the Euclidean normalized tensor coordinates is exactly \(1/r_2=m^{-8}\). In particular an actual local read dominated by the entire finite gauge-noise averaging need not introduce a numerical degeneracy. If one estimates \(m\) by the certified positive series, this gives a direct interval bound for the inverse of this **one factor** with no arbitrarily selected beta. At large τ the diagonal E entry is \(1-45/(4\tau)+O(\tau^{-2})\), and the opposite-chirality E entry is \(3/(4\tau)+O(\tau^{-2})\). The actual conditional pure T2 coefficient is \(1-11/\tau+O(\tau^{-2})\). This is an explicit native source of hypercubic E mirror admixture in a raw one-step conditional gauge-only terminal read, not a statement that the full physical renormalized O exhibits this admixture.

Binding for use in the actual original Columns gauge block: the first-jet map W_p of §7 has to reproduce the constant curvature affine test in exactly the actual fine/stationary units, or else its entire true linear map must be composed with this factor (and possibly all allowed complete local stencils). The other contributions of the actual fit, the independent source normalization and scalar/guard restorations remain. In particular neither composing the above inverses across levels nor declaring \(r_1^{-1}\) the physical O normalization is valid without proving the corresponding complete original source map. This is a finite identifiable gauge component of that task, not the final qO ratio.


## Numerical reproducibility

Accompanying check_np_original_conditional_clover_gauge_dec28.js independently evaluates all 300 unordered same-root loop pairs (24 identical, 120 shared, 156 disjoint) using exact BigInt quaternion products on a rational unit sphere axis-isotropic fixture. The fixture's first and second moments test every formula, including the arbitrary-predictor simplification, but it is not the true conditional law or an assumed physical stiffness. The actual central noise functions are independently enclosed at t=0,1,10 by directed positive derivative series. For example, at t=1 the bounds for m,v,b are [0.24019372387008872,0.24019372387009094], [0.27941882838972953,0.27941882838973203], [0.03922510451963929,0.0392251045196428]; at t=10 they are [0.8541853083236689,0.854185308323694], [0.7437444075028822,0.7437444075029084], [0.6583258766705091,0.6583258766705449]. These are arithmetic regression inputs only; the actual original \(\tau=\beta_{s+1}\kappa_{\rm noise}\) is not specified numerically by the selected trajectory. The code does not simulate the true full gauge measure or substitute a different chosen original source.


## Independent review receipt

Separate agent 944math independently reviewed §§1–8, including the literal conditional law, output-bra restriction, all-rank fine-word reading, nonflat quaternion covariance, strict raw variance bound, clover cross-edge signs, repair threshold, exact Cartan Taylor coefficient, strict anisotropy, large-stiffness expansion, general nonflat predictor simplification and E/T2 inverse. Accepted narrowly as stated; the output-dependent likelihood caveat, actual forward first-jet supplier, original full compact source/guard restoration and physically normalized observable are not inferred from this result. Independent model-family mathematical review, not external refereeing. The original checker was independently replayed with PASS 24 diagonal, 120 shared, 156 disjoint pairs and matching directed moment enclosures.
