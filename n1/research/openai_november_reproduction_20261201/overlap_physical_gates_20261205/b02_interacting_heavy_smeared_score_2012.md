# B02: an actual interacting heavy-Pf half-source with vanishing ordinary-normalized signed covariance

This theorem uses the original gauge probability on the canonical capped overlap regulator: all periodic gauge links in product Haar, native Wilson at \(\beta=4\log N\), actual smooth nonnegative collar normalized to w(1)=1, and full massive adjoint Majorana Pfaffian \(p_m\), with original two-cut AP fermionic period. The initial physical mass window here is **heavy** (the final section widens it to \(Nm_N/(\log N)^2\to\infty\)): \(0<m_N\le1\), \(N m_N\ge(\log N)^{12}\) for large N. In particular it allows \(m_N\downarrow0\) in lattice units while \(N m_N\to\infty\), not bounded physical mass or massless. No configurations are selected by rare bump events.

With a fixed smooth positive-half physical envelope away from both cuts, we construct strictly half-supported signed, gauge-invariant score observables \(F_N\), with
\[
 \|F_N\|_{L^2(\mu_{m_N})}>0,\qquad
 \frac{|\langle\Theta F_N F_N\rangle_{\mu_{m_N}}|}
 {\langle |F_N|^2\rangle_{\mu_{m_N}}}\longrightarrow 0 .
\]
This is an interacting **non-obstruction family**, not a universal RP theorem. The score construction includes the divergence/Jacobian of the gauge source flow, the literal Wilson and collar contacts, and a controlled finite-range approximation of the Pf derivative, while the probability law always uses the complete, untruncated Pfaffian.

## 1. Exact interacting Haar Ward identity and strict half support

In one positive-half physical compact subregion pick a fixed smooth real nonnegative envelope \(\phi(x/N)\), positive on a smaller nonempty open subregion. Use one fixed orientation of spatial plaquettes p on a regularly spaced sublattice, with plaquettes pairwise link-disjoint; their number in the region is \(\asymp N^4\). Pick one target spatial link \(e_p\) per plaquette. Define the literal gauge scalar \(g_p=\frac12\operatorname{ReTr}_{\rm fund}U_p\), neighboring Haar right/left invariant metric gradient \(\nabla_{e_p}g_p\), and
\[
 G=\sum_p\phi_p g_p,\qquad X_+=N^{-1}\sum_p\phi_p\nabla_{e_p}g_p\cdot\nabla_{e_p}.
\]
All local metric gradients are gauge-covariant, so this is a covariant one-link source flow with a fixed macroscopic envelope. Let \(X_-=\Theta X_+\Theta\). Positive/negative vectors and the plaquettes their link derivatives touch are disjoint for large N, with separation \(\ge cN\) from each other and the seams. Their full product-Haar divergences \(d_\pm\) are half-local.

Write \(\rho=e^{-\beta E}w\,p_m\), \(L=\log p_m\), and \(L_g=-\beta E+\log w\) on positive density. Define full scores \(S_\pm=d_\pm+X_\pm L_g+X_\pm L\). Haar integration by parts gives
\[
 E_\mu S_\pm=0,\quad E_\mu(S_\pm H)=-E_\mu(X_\pm H),\quad
 E_\mu S_+S_-=-E_\mu[X_+X_- L].
\]
For the final identity, \(d_-\) and \(X_-L_g\) depend only on their own half, so \(X_+\) annihilates them. The smooth nonnegative collar may vanish: full density extends smoothly by zero from an admissible neighborhood (Wilson gap extends around strict compact cap). Full scores at positive density are fixed finite-N L² by \((X\rho)^2\le C_N\rho\) for any fixed smooth bounded vector field on the compact gauge group, following Taylor along the field and nonnegativity. Interpret \(\rho S_-\) as \(\operatorname{div}(\rho X_-)\), a smooth global density; integration of \(\operatorname{div}(\rho S_- X_+)\) gives the mixed identity without boundary division. On the zero set that integrand has zero contribution: factorize gauge product into positive/negative affected plaquette sets and unchanged set, and use that nonnegative smooth collar factors and their first derivative vanish at a zero. A mixed derivative acts at most once on either affected local factor, and the unchanged zero factors are not acted on. Thus no hidden hard-cut contact remains.

Use a strictly local polynomial log determinant \(\widetilde L\) below, with support radius smaller than the physical buffer. Set \(T_\pm=d_\pm+X_\pm L_g+X_\pm\widetilde L\) and \(e_\pm=S_\pm-T_\pm=X_\pm(L-\widetilde L)\). The T scores are genuinely half-supported, not just almost-local lattice fields. Opposite-full-score Ward identities give \(E[S_+T_-]=E[T_+S_-]=0\), also for these L² functions by truncation, or directly because on each disjoint half fiber T is a scalar independent of the integrated flow. Hence
\[
 \mathrm{Cov}(T_+,T_-)=E[X_+X_-L]+\mathrm{Cov}(e_+,e_-).
\]
This sign is important: the exact full score covariance has the opposite mixed-log-Pf sign, but the half-local projected score has the displayed plus sign. No estimate of large collar-score values is used to bound covariance.

## 2. Uniform locality and derivative errors with the original Pf law

Let \(H=\gamma_5 X\) be the Hermitian gapped finite-hop Wilson kernel, with gapped spectral support \(g\le |H|\le R_0\) uniformly on the original collar. Write \(V=\gamma_5\mathrm{sgn}H\), \(D_m=\frac{1+m}{2}(I+e V)\), \(e=(1-m)/(1+m)\). Orient the Pf as positive at m=1; no sign change for m>0 because \(D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D\), hence invertible, \(p_m>0\), ≤1. Apart from a gauge-independent scale,
\[
 L=\tfrac12\Re\operatorname{Tr}\log(I+eV).
\]
Approximate \(V_J=\gamma_5(H/R)\sum_{j=0}^J c_j(I-H^2/R^2)^j\) with \(R>R_0\), \(c_j=\binom{2j}{j}/4^j\), and
\[
 \widetilde L=\tfrac12\Re\operatorname{Tr}\sum_{r=1}^{K}\frac{(-1)^{r+1}e^r}{r}V_J^r.
\]
The contraction \(I-H^2/R^2\) has norm q<1 uniformly; truncation \(\|V_J\|\le1\) since its scalar sign series is monotone in partial sums in absolute value, and multiplication by γ₅ is unitary. Link derivatives of \(\|V-V_J\|\) also hold in trace norm: for 1 or 2 unit endpoint link derivatives the tails are \(C(1+J)^2q^J\), up to replacing q by a slightly larger fixed q<1. Indeed differentiating one/two factors produces \(j\) or \(j^2\) prefactors, and at least one differentiated factor has O(1) trace norm supported near this link; other legs have uniformly bounded norm. The exact unsummed derivatives have O(1) trace norm. Any second derivative along two disjoint local source links also obeys the same bound; no dimension factor is needed before summing links. From differentiating the logarithm series and telescoping \(V^r-V_J^r\), for up to two link derivatives,
\[
 |\partial^{\le2}(L-\widetilde L)|
 \le C m^{-3}(1+J+K)^C\,[q^J+e^{-c mK}].
\]
An elementary direct proof bounds the derivative of \(V^r/r\) by \(1+r\) times products of bounded operator/trace-class link legs, compares V with V_J with at most one extra r from telescoping, then sums geometric series. The first derivative tail is even cheaper. Formula exact on the full physical collar; no assumption that the measure resembles Gaussian. Terms of \(\widetilde L\) are traces of closed gauge paths of maximum length \(K(2J+1)\). A local source link derivative therefore only reads the links within this distance; for opposite source supports separated further, \(X_+X_-\widetilde L=0\). This also makes \(T_\pm\) strictly half-supported.

Choose \(J\asymp c_\delta\sqrt{mN}\), \(K\asymp c_\delta\sqrt{N/m}\) with small fixed prefactors, so the path length is within the physical buffer and each truncation exponent is at least \(c\sqrt{mN}\). Sum over at most O(N⁴) and O(N⁸) source link derivatives for one/two fields. Gauge-field-dependent source coefficient derivatives remain local, and the opposite derivative never hits a coefficient of the other source. Consequently both \(\sup |e_\pm|\) and \(\sup |X_+X_-L|\) are bounded by \(N^C\exp(-c\sqrt{mN})\) in the stated window (m≥1/N eventually). Actual interacting centered covariance of T is bounded likewise uniformly, even before any L² denominator estimate. Original AP and period enter all H, V, and real trace paths; not replaced by a different seam law.

## 3. Nonvanishing actual variance: true Haar star test and positive response

First bound mean plaquette Wilson energy under the full original physical measure, without assuming free thermal law. Put \(V_4=N^4\), and integrate all links in an identity polydisc of radius b=\(\beta^{-1/2}\). Product Haar mass is ≥\((c b^3)^{4V_4}\), Wilson+collar cost ≥e^-C V₄, all plaquettes safely inside the actual support. Compare D to D_f on this domain by uniform Wilson gap and ∥ΔH∥≤Cb, so ∥ΔD∥≤Cb. At most \(C V_4 b^4\) free overlap singulars are below 2Cb: near its only zero the free symbol is comparable to momentum distance (with AP no exact temporal zero), and discrete 4D packing bounds the count. Higher singulars of D are ≥half their free value by Weyl; \(D_m\)'s singulars are at least those of D by GW. The finite free sum of negative log singulars is O(V₄) by AP shell counting. Lower singulars of \(D_m\) are at least m. Thus throughout this polydisc
\[
 p_m\ge\exp[-C V_4(1+b^4|\log m|)].
\]
In the window \(m\ge N^{-1}\) and β=4log N this is ≥e^-C' V₄. Hence \(Z\ge\exp[-C V_4(1+\log\beta)]\). Since p_m and normalized w are ≤1, a Wilson energy tail bound from \(e^{-\beta E}\) gives \(E_\mu[E]/V_4=O(\log\beta/\beta)\). Space-time translation invariance holds with the native AP sign (translating the distinguished AP crossing is conjugate by the corresponding diagonal fermion sign change); each plaquette orientation therefore has that same upper scale, up to the fixed number of orientations. By elementary Markov, the event that every plaquette touching a given link is in a fixed very small identity chord ball has probability \(1-O(\log\beta/\beta)\), uniformly in that link.

For one-link Haar conditional, fix its full exterior. On the set of exteriors admitting some completion for which the incident star is in that tiny ball (exterior probability \(1-o(1)\)), each Wilson star term is a quaternion inner product with a unit vector, and all such vectors are close to the safe link completion. The actual local Wilson minimizer \(u_*\), normalized sum of these target quaternions, is close to all and safely admissible. The star action at u is exactly its min plus \(|\sum b_j|(1-u\cdot u_*)\), with \(|\sum b_j|\) uniformly between positive constants because the star vectors align. Thus bare local Haar normalizer is at most \(C\beta^{-3/2}\) times the minimizing weight; balls of radius c\(\beta^{-1/2}\) centered at two oppositely shifted geodesic tangent points around \(u_*\) each have at least \(c\beta^{-3/2}\) times that weight. These balls stay safely within the true collar, whose affected factors have uniform lower bounds; all other factors unchanged. For the selected plaquette g, its link gradient on S³ has squared norm proportional to \(1-(u\cdot b_p)^2\); by the opposite displacement, one of the balls has it everywhere ≥c/β (shrink their radii by fixed ratio). No Gaussian replacement of the physical conditional is made.

To compare actual massive Pf weights of any two allowed completions of this link, center a full-spacetime exponential graph weight W at its two endpoints. The gapped Wilson sign resolvent identity yields \(\Delta D=W K_e W\) with \(\|K_e\|_1\le C\) uniformly, by rank O(1) of its microscopic ∆H and conjugated resolvents. A radius L projection cuts to rank O((L+1)^4) and leaves trace tail \(O(e^{-cL})\). Relative determinant with inverse singular bound 1/m has absolute upper magnitude at most \((1+C/m)^{C(L+1)^4}\exp(Cm^{-1}e^{-cL})\): for a rank-r plus trace-class decomposition, first r singulars ≤C/m and remaining singulars bounded by the trace tail via the rank shift, while \(|\det(I+A)|\le\prod_j(1+s_j(A))\). Reverse the two endpoints for lower bound. Choose \(L\asymp1+|\log m|\) to obtain
\[
 |\log p_m(U')-\log p_m(U)|\le C(1+|\log m|)^5
\]
uniformly on this true conditional star. Therefore the above small balls have actual conditional probability ≥\(\exp[-C(1+|\log m|)^5]\) under the original positive Pf and star weights, and
\[
 E_\mu |\nabla_{e_p}g_p|^2\ge c\beta^{-1}\exp[-C(1+|\log m|)^5]
\]
uniformly over chosen links for large N. The denominator concern is now addressed by the source's actual response:
\[
 E[X_+G]=N^{-1}\sum_p\phi_p^2 E|\nabla_{e_p}g_p|^2
 \ge c N^3\beta^{-1}\exp[-C(1+|\log m|)^5].
\]
By \(E[S_+(G-EG)]=-E[X_+G]\) and \(\|G-EG\|_2\le C N^4\), it follows that
\(\|S_+\|_2\ge c(N\beta)^{-1}\exp[-C(1+|\log m|)^5]\). Uniform truncation error e₊ is exponentially sharper in the stated window, so \(F_N=T_+-E T_+\) retains half this lower bound. Reflection covariance is \(O(N^C e^{-c\sqrt{mN}})\) from §1–2. Since \(\sqrt{mN}\ge(\log N)^6\) and \(|\log m|\le\log N\), ordinary variance normalization leaves a ratio tending zero. For fixed positive m this gives the simpler denominator \(c/(N\beta)\) and an e^-c√N covariance bound.

## Signed covariance identity for the bare half-local gauge score

If one omits the Pf derivative entirely and uses \(B_\pm=d_\pm+X_\pm L_g\), the exact identity is
\[
 \mathrm{Cov}(B_+,B_-)=E[X_+X_-\log p_m]+\mathrm{Cov}(X_+\log p_m,X_-\log p_m).
\]
It follows from the same opposite-support score identity with \(S_\pm=B_\pm+X_\pm\log p_m\). This exposes the actual signed mixed Pf covariance term that is still needed at physical bounded mass, where one cannot replace the Pf score by its half-local truncation with controlled small error. It is not signed by the symmetry, nor by the free center Hessian alone. No critical-mass or massless continuum conclusion follows from the heavy theorem.

## Upgrade: Dirichlet score and Krylov determinant, so only \(m_N N/(\log N)^2\to\infty\) is needed

This replaces the degree-product \((\log N)^{12}\) sufficient window in the preceding theorem by \(m_N N/(\log N)^2\to\infty\), and replaces both exponential-error and one-link estimates. The same full original Pf law, exact Ward identities, fixed physical envelope, and ordinary L² conclusion hold. There is no claim at bounded physical mass.

### Accretive compressed inverse gives truly half-supported log-Pf *source*, with no global local-log approximation needed

Keep the exact \(D_m\) and define \(D_{m,J}=(1+m)I/2+(1-m)V_J/2\). Both operators and every principal compression are accretive with \(\Re D\ge m I\), because V unitary, \(\|V_J\|\le1\), and real part is bounded below by negative operator norm. Thus their inverse operator norms on any compression are ≤1/m; no spurious boundary Wilson sign problem is introduced because we **compress the Dirac matrix after approximating the gapped sign**, not the Wilson sign of a truncated Wilson kernel.

Fix a source link ℓ and use graph distance from its two endpoints; all its ordinary endpoint Haar derivatives are included below. Free massive kernel locality is not needed here: the *actual* \(D_m\) on any allowed gauge history has exponential matrix-entry decay with a uniform fixed rate, immediately by the polynomial Wilson sign approximation (its operator norm tail is O(q^J), and degree 2J+1 has hopping range ≤2J+1). Let \(\mathscr W_a=e^{a\,d(\cdot,\ell)}\); Schur row/column sums and \(|d(x,\ell)-d(y,\ell)|\le d(x,y)\) give \(\|\mathscr W_a D_m \mathscr W_a^{-1}-D_m\|\le Ca\) for sufficiently small a, and likewise reciprocal conjugation. Choosing \(a=c m\), weighted full and compressed inverse norms are ≤2/m by Neumann. This is mass-dependent exponential decay, independent of the thermal exterior.

Take a ball P of radius \(R=c_\delta N\) around ℓ within the half buffer, and a concentric inner radius R/2 ball \(P_{\rm in}\). Put \(Q=I-P\) and \(C=P D_m P\) on P-range. The geometric resolvent identity
\[
 P D_m^{-1}P-C^{-1}=-P D_m^{-1}Q D_m P C^{-1}
\]
and the weighted full inverse give difference ≤\(C m^{-2}e^{-c mR}\) sandwiched with \(P_{\rm in}\). Meanwhile the one-link differentiated sign resolvent gives \(\partial_\ell D_m=W_\ell K_\ell W_\ell\) with \(W_\ell=e^{-\eta d(\cdot,\ell)}\), \(\|K_\ell\|_1\le C\), using one rank-O(1) \(\partial_\ell H\) and conjugated gapped Wilson resolvents. Its portion outside \(P_{\rm in}\) in at least one leg has trace norm O(e^-cR). It follows that using \(C^{-1}\) instead of the global inverse inside \(\frac12\Re\operatorname{Tr}(D_m^{-1}\partial_\ell D_m)\) costs ≤\(C m^{-2}e^{-c mR}\). Then use \(\widehat C=P D_{m,J}P\) and \(P(\partial_\ell D_{m,J})P\) in that trace. The same uniform accretivity and polynomial derivative error bound the additional cost by \(C m^{-2}(1+J)q^J\). Choose \(J\asymp c'_\delta N\) so the ball expanded by hopping range 2J+1 still stays in the same half. The resulting approximate endpoint score
\[
 \widehat P_\ell=\tfrac12\Re\operatorname{Tr}\bigl[\widehat C^{-1}P(\partial_\ell D_{m,J})P\bigr]
\]
depends exclusively on half links. Contract with the actual gauge-covariant vector-field coefficients. It is individually gauge-covariant in the endpoint generator and produces a gauge-invariant half scalar because P is a site projection commuting with gauge transformations. Gauge sign and AP signs used are exactly those of the original links. The half-local score error now costs ≤\(N^C e^{-cmN}\).

For the true mixed log derivative, use
\[
 \partial_{\ell'}\partial_\ell L=\tfrac12\Re\operatorname{Tr}\{ -D_m^{-1}(\partial_{\ell'}D_m)D_m^{-1}(\partial_\ell D_m)+D_m^{-1}\partial_{\ell'}\partial_\ell D_m\}.
\]
The first term is bounded by \(Cm^{-2}e^{-c m d(\ell,\ell')}\) by the two localized trace-class factorization and weighted inverse between the two site weights. Explicitly \(W_\ell D_m^{-1} W_{\ell'}\) has norm ≤\((2/m)e^{-a d(\ell,\ell')}\) by \(\mathscr W_a\) conjugation centered at ℓ and triangle inequality; the other inverse leg is analogous. For distinct far links, \(\partial_\ell\partial_{\ell'}H=0\). The twice-differentiated gapped sign resolvent has an intermediate resolvent connecting the two microscopic derivative supports; conjugated Wilson exponential resolvent cost gives trace norm \(Ce^{-c d(\ell,\ell')}\) after the resolvent integral. Thus the mixed term squared across opposite sources also costs \(N^C e^{-cmN}\) after summing with the given macroscopic separations. The exact full-score identities of §1 remain valid for half-local source approximation \(\widehat P_\ell\) even though it need not be a global gradient: only local support and its uniform error were used to bound the reflected covariance.

### Rank O(log(1/m)), not O(log⁴(1/m)), for local Pf ratio
For a one-link change with gapped Wilson endpoint H,H', \(\Delta H=H'-H\) has rank O(1). The difference of their degree-(2J+1) sign polynomials has image in the Krylov span \(\sum_{j=0}^{2J}(H')^j\operatorname{Ran}\Delta H\) by \(H'^r-H^r=\sum_{j=0}^{r-1}(H')^j\Delta H\,H^{r-1-j}\). This yields rank O(J) independent of the volume of a geometric ball and also after multiplying by constant γ₅, (1−m). The tail *difference* has trace norm O((1+J)q^J): writing B=I−H²/R₀², B' analogously (choose R₀ to exceed the spectral radius), \(\|B'-B\|_1=O(1)\) and telescoping gives \(\|B'^j-B^j\|_1\le C j q^{j-1}\); similarly \(H'B'^j-HB^j\). Thus for the relative determinant with inverse norm 1/m, take J≈\(C(1+|\log m|)\), the trace tail costs O(1), and each of the O(J) rank singulars has log cost O(1+|\log m|). Applying in each direction gives the improved true star estimate
\[
 |\log p_m(U')-\log p_m(U)|\le C(1+|\log m|)^2 .
\]
The full interacting Haar star variance proof from §3 now gives \(\|F_N\|_2\ge c(N\beta)^{-1}\exp[-C(1+|\log m|)^2]\), while reflected covariance costs \(N^C e^{-cmN}\). Hence the variance-normalized covariance tends zero whenever \(m_NN/(\log N)^2\to\infty\), e.g. \(m_N=(\log N)^3/N\). The gapped fixed physical massless criterion \(m_NN=O(1)\) remains unaddressed; accretive compression error there cannot be made exponentially small by a half-domain approximation of this size.