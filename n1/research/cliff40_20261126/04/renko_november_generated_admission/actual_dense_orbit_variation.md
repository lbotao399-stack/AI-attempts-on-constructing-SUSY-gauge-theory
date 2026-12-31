# Dense complex site orbits and orthogonal terminal scores in the actual Wilson–Majorana history

Issue #138, C15, Wilson–Majorana, PR #274. Scientific input **27703e60f87b0c81f45105b621154eae2a89afbb**, local work by OpenAI Codex under the existing Issue assignment to Renko6626. The results apply to the full raw history of any nonempty finite sequence of the actual changing steps from the bare Wilson–Majorana action. The terminal gauge bonds here are fundamental, the gluino is adjoint, and the spin seam is antiperiodic. The real-base assertions include arbitrary rough targets. The statements concern the terminal conditional body with the retained field set to zero.

* Along dense complex site-gauge orbits, the body is exactly its positive real-base value. The raw normalized complex history law nevertheless has exactly computable absolute moments under the true real terminal marginal. On an even checkerboard its log total variation at **every real base** is comparable to the number of sites times the true last-step strength times the square of a small per-bond radius, uniformly for that strength bounded away from zero.
* At every real base there is an all-orders, square-summable family of derivatives of the actual normalized expectation of any square-integrable history insertion. Marks are the three gauge rotation axes on arbitrary subsets of an independent set of terminal sites, using at most one axis per site. The estimate costs one factor of the square root of eight times the last strength per derivative. It uses the full tagged posterior, and holds with all three-axis multiplicities in the same sum.

## 1. The signed history and the lifted gauge action

Use the physical dilation in W2, the hierarchical gauge calendar and the Gaussian history composition at the input. If elementary fermion substeps have means $A_i=Q_i/\sqrt3$, then $q_0=I$, $c_0=0$, $q_i=A_iq_{i-1}$, $c_i=I/3+A_i c_{i-1}A_i^T$. Write $q=q_n$, $c=c_n$, $M=D_W(m;U_0)+q^Tc^{-1}q$. Each $Q_i$ reads its prescribed field at its own stage. Denote the complete pre-final-noise scalar measure on the original gauge fields and discrete tags by $d\mu(H)$. This contains
\[
 f(H)=\det(c)^{1/2}\frac{\operatorname{Pf}(C_f M)}{\operatorname{Pf}(C_f)}
\]
times the bare gauge weight, every previous normalized noise, every likelihood including the last one, and the original Haar and counting measures. The signed Gaussian factor is an actual oriented Pfaffian ratio. The pinned massive-history theorem proves $f>0$ at real $m>0$. At $m=0$ it gives $f\ge0$ by continuity and strictly positive total mass by the antiperiodic identity-field neighborhood. Thus in both cases $\mu$ is finite with $0<\mu(1)<\infty$. The physical bare-window statement uses its intersection with these masses. Critical tuning that enters $m<0$ requires new sign control.

Write $P_b(H)$ for the actual last tagged predictor on the positive bond $b:u\to v$. Set $a_b(V,H)=\tfrac12\operatorname{tr}(V_bP_b^{-1})$ on the whole complexified target. For real $V$ it lies in $[-1,1]$. Use the true last strength $t=\beta_{\rm last}\operatorname{penalty}_{\rm last}>0$. With probability Haar $dW$, define
\[
 \Phi(s)=\int_{SU(2)}e^{s\,\operatorname{tr} W/2}\,dW,\qquad
 D(V)=\Phi(t)^{-|E|}\int e^{t\sum_b a_b(V,H)}d\mu(H),\qquad
 d\nu_V(H)=\frac{e^{t\sum_b a_b(V,H)}d\mu(H)}{\Phi(t)^{|E|}D(V)} . \tag{1}
\]
The constant $e^{-t}$ in the physical penalty cancels in its individual original Haar normalizer. The sign and normalization of the other factors in (1) are unchanged. Once the final real bonds are Haar-integrated, $q_{\rm term}(dV)=D(V)dV/\mu(1)$ is a probability measure. This marginal concerns the body at retained field zero. The physical partition integrates the retained Berezin field as well.

For any real site gauge $g$, extend its values from each retained embedded root to the next finer lattice (identity on the other sites), recursively through all earlier stages. Integrated gauge fields undergo their own periodic site transformations. The bare Wilson operator conjugates by the sitewise adjoints with the same spin seam; each path in $Q_i$ telescopes to its two endpoints. Thus $q$ intertwines the original and terminal site adjoints, $c$ transforms by terminal orthogonal conjugation and $M$ by original orthogonal conjugation. These site and spin lifts have determinant one and commute with $C$. Each Pfaffian, Berezin measure and determinant factor is preserved. At every true gauge step the same discrete tags keep their likelihood and the predictor transforms by its endpoint gauges. All earlier noises remain unchanged. Consequently $H\mapsto gH$ preserves $\mu$, and $P_b(gH)=g_uP_b(H)g_v^{-1}$. The input is used on the actual calendar; this argument does not pull all later transports back to one fixed bare gauge field.

At real $V$, (1) gives $D(g\cdot V)=D(V)$. On finite complex compact subsets (1) is dominated, so $D$ is holomorphic on the whole product of $SL(2,\mathbb C)$ gauge bonds. The hard branch data remain real inside $H$. In particular for independent real anti-Hermitian traceless generators $X_x$, the entire function $D((\exp(z_xX_x))_x\cdot V)$ is constant. Apply the one-variable identity theorem successively starting at real parameters. In fact full complex site covariance of the scalar follows by complexifying local Lie coordinates and connectedness. The one-parameter argument suffices below. Hence $\nu_Z$ exists as a complex measure for every orbit point considered here.

The sourceful object is its original Berezin polynomial integrated with all physical insertions before projection to the body. For $m>0$, in the normalized fixed-history Gaussian exponent the retained quadratic is $-\chi^T C_c G\chi/2$ with $G=c^{-1}-c^{-1}q M^{-1}q^Tc^{-1}$. Original linear rows $F$ contribute $+\eta^TFM^{-1}q^Tc^{-1}\chi-\eta^TFM^{-1}C_f^{-1}F^T\eta/2$. Commuting insertions, nonlinear sources, coincidences and any intermediate-field insertions are taken in their original raw Berezin integrals, including induced contacts. The rest of this note tests the body measure and, where specified, individual integrable original payoffs. For $m=0$ on singular histories the raw source polynomials require no division by $f$; applying a normalized $L^2$ bound to them separately requires such a representation and its moment bound.

## 2. Exact dense-orbit absolute moments

Take any set $S$ of terminal sites whose incident bonds have exactly one endpoint in $S$ whenever touched (independent sites, with no incident self-loop). For $x\in S$ choose a real unit vector $n_x$ and $g_x=\exp(r_x n_x\cdot\sigma)$, $r_x\ge0$; put $g=I$ elsewhere. Set $Z_b=g_u V_b g_v^{-1}$. Each touched bond is obtained by a single positive Hermitian multiplication on the left or its inverse on the right; the log operator norm of that bond is exactly $r_x$. Write $c_b=\cosh r_x$ there and $c_b=1$ elsewhere. For any real predictor,
\[
 \Re a_b(Z,H)=c_b a_b(V,H).
\]
Indeed the scalar part of $g$ is $\cosh r_x$, and $\operatorname{tr}((n\cdot\sigma)W)$ is purely imaginary for $W\in SU(2)$. For an incoming bond use cyclicity to place $g_v^{-1}$ next to $P_b^{-1}V_b$; its minus sign changes only the imaginary part. Since $D(Z)=D(V)>0$, the Radon–Nikodym derivative $T=d\nu_Z/d\nu_V$ on the **original real history** satisfies
\[
 |T|=\exp\!\big(t\sum_b(c_b-1)a_b(V,H)\big),\qquad
 \|\nu_Z\|_{\rm TV}=E_{\nu_V}|T|.                                      \tag{2}
\]
Here total variation means the norm (total mass of the variation measure). For every real $p$ compactness gives the exact identity
\[
 E_{q_{\rm term}} E_{\nu_V}|T|^p
 =\prod_{b\in E}\frac{\Phi(t[1+p(c_b-1)])}{\Phi(t)}.                   \tag{3}
\]
To prove it, restore (1) and integrate each independent **terminal Haar variable conditional on the full original history**. Right translation by $P_b^{-1}$ preserves Haar, and the remaining $\mu(1)$ cancels. The identity allows all correlations between any predictors. In (3) only the case $p=1$ is a moment of the total variation itself. For other $p$ it is the moment of the absolute Radon–Nikodym derivative.

Write $F=\log\Phi$. This is convex, $F(0)=0$, and $F(t)>0$ for $t>0$, by strict Jensen for the nonconstant centered real Haar halftrace. Thus $F(tc)-F(t)\ge(c-1)F(t)$ for $c\ge1$. From (2) and (3),
\[
 F(t)\sum_b(c_b-1)
 \le\log\sup_{V\ \mathrm{real}}\|\nu_{g\cdot V}\|_{\rm TV}
 \le t\sum_b(c_b-1).                                                    \tag{4}
\]
In a family with $t\ge t_0>0$, $F(t)/t\ge F(t_0)/t_0$, again by convexity. Hence bounded supremum on these orbit deformations is equivalent to $t\sum_b(\cosh r_b-1)=O(1)$, with $r_b=0$ on untouched bonds. For common small radius on $k$ touched bonds this is $tkr^2=O(1)$. This identifies a dense radius scale using the actual signed integral, distinct from the sparse angular sufficient estimate of the input. Neither an orbit identity nor (4) locates zeros off these orbits. For four-tori with all periods at least three the graph is simple of degree eight, and any maximal independent set has $|S|\ge|\Lambda|/9$ since its closed neighborhoods cover $\Lambda$. This supplies a positive fraction of touched bonds also for odd periods. Equation (3) applies even on a short torus when its stated site-set condition holds, with all positively oriented bonds counted at their actual multiplicities.

## 3. A lower bound at each real base

Take the simple four-torus (each terminal period at least three) and a common $r$ on $S$, $c=\cosh r$. To prove a pointwise result, introduce a real strength variable $s$ in just the active bonds incident to $S$. Define
\[
 H_V(s)=\int\exp(s\sum_{\rm active}a_b+t\sum_{\rm other}a_b)d\mu .
\]
Only this comparison varies $s$. The physical denominator in (1) and (2) is evaluated at $s=t$ with its original fixed $\Phi(t)$. Then $\|\nu_{g\cdot V}\|_{\rm TV}=H_V(ct)/H_V(t)$ and convexity of $\log H_V(s)$ gives
\[
 \log\|\nu_{g\cdot V}\|_{\rm TV}\ \ge\ (c-1)\log[H_V(t)/H_V(0)].       \tag{5}
\]

Average the integrand over independent real site gauges $h_x$ at all sites by the measure-preserving lift of §1. Each real transformed prediction gives the halftrace of $V_b h_vP_b^{-1}h_u^{-1}$. With the other variables fixed, the eight halftraces at $x\in S$ sum to $h_x\cdot A_x$ in the real quaternion scalar product, where
\[
 A_x=\sum_{b:x\to v}V_b h_vP_b^{-1}
     +\sum_{b:u\to x}V_b^{-1}h_uP_b,\qquad R_x=|A_x|\le8.
\]
The incoming expression follows by cyclicity and invariance of a real quaternion scalar under inversion. Each active term appears once. Integrating all the independent $h_x$ for $x\in S$ gives
\[
 H_V(t)/H_V(0)=E_0\prod_{x\in S}\Phi(tR_x),
 \qquad \log[H_V(t)/H_V(0)]\ge\sum_{x\in S}E_0 F(tR_x).                \tag{6}
\]
Here $E_0$ retains $H$ and all other real site gauges with their full inactive-bond weight. The inequality is Jensen's inequality and requires no independence of the $R_x$.

When the four periods are even and $S$ is either checkerboard, there are no inactive bonds; all the remaining gauges are independent Haar at fixed $H$. For each $x$, the eight neighbors are distinct. Every summand of $A_x$ is an independent unit Haar quaternion at that fixed $x$, giving $E_0 R_x^2=8$. Since $R_x\le8$, $E_0R_x\ge1$. Convexity and monotonicity of $F$ on $[0,\infty)$ give $E_0F(tR_x)\ge F(t)$. Together with the upper bound in (2) this proves at **each** real $V$, for any fixed axes,
\[
  (c-1)|S| F(t)\le\log\|\nu_{g\cdot V}\|_{\rm TV}
             \le 8(c-1)|S|t .                                           \tag{7}
\]
At $t\ge t_0>0$ the crossover $|S|t(\cosh r-1)=O(1)$ is now necessary and sufficient even for any preassigned sequence of real targets including identity.

For general independent $S$ on the simple torus a weaker lower bound also holds at each $V$. At fixed $H$ under $E_0$, fix all real gauges except one neighbor $u$ of $x$. Each inactive bond incident to $u$ contributes linearly in the four quaternion coordinates of $h_u$. Thus its conditional density relative to probability Haar is $e^{a\,q\cdot n}/\Phi(a)$ with $0\le a\le 8t$, $|n|=1$. For $0<\delta\le1$, a Euclidean cap on $S^3$ about a point of $S^3$ has Haar probability between $\delta^3/32$ and $2\delta^3$. Indeed it is $(2/\pi)\int_0^{2\arcsin(\delta/2)}\sin^2 y\,dy$; use $2y/\pi\le\sin y\le y$ on $[0,\pi/2]$ and $\delta\le2\arcsin(\delta/2)\le\pi\delta/2$. Integrating a cap of radius $(1+a)^{-1/2}$ about $n$ gives a density supremum at most $32e^{1/2}(1+a)^{3/2}\le64(1+8t)^{3/2}$. The distinct-neighbor condition leaves exactly one term of $A_x$ depending on $h_u$, an isometric translate on $S^3$. A radius-$\rho$ ambient ball intersects $S^3$ inside a cap of radius $2\rho$ about any point in the intersection. With $\rho=(16\sqrt{1+8t})^{-1}$ the conditional probability $R_x<\rho$ is at most $64(1+8t)^{3/2}16\rho^3\le1/2$. Consequently (5)–(6) imply
\[
 \log\|\nu_{g\cdot V}\|_{\rm TV}\ge
 \tfrac12(c-1)|S|F\!\left(t/(16\sqrt{1+8t})\right).                     \tag{8}
\]
At fixed positive $r,t$ this grows linearly in $|S|$ on both odd and even simple tori. The sharper all-base comparison proportional to $t|S|$ in (7) uses the full even checkerboard. The factors in (3)–(8) use the true terminal $t$ at each history length with no common earlier-stage strength.

## 4. All-order real mixed site-score estimate

Take any fixed real $V$, independent $S$ as in §2 and a bounded or square-integrable payoff $K(H)$ with no explicit terminal argument. For $x\in S$ and $v\in\mathbb R^3$ put $X(v)=i\,v\cdot\sigma$ so that $X(v)^2=-|v|^2I$. The infinitesimal rotation multiplies outgoing target links on the left by $\exp(zX(v))$ and incoming targets on the right by $\exp(-zX(v))$. Thus the real score $s_{x,v}(V,H)$ is $t$ times the sum of the oriented first derivatives of the actual halftraces of all incident bonds. The physical generators $-i\sigma_a/2$ are obtained by scaling $v=-e_a/2$. In particular all bounds below scale multilinearly with the chosen physical generator norms.

For $A\subset S$ choose an axis assignment $j:A\to\{1,2,3\}$ and write $s_{A,j}=\prod_{x\in A}s_{x,e_{j(x)}}$, including the empty product. Distinct marked sites have disjoint incident bonds. Let $\partial_{A,j}$ differentiate once in each of their real site rotations. Because the scalar denominator is constant along the orbit, differentiation on compact variables yields exactly
\[
 \partial_{A,j} E_{\nu_V}K=E_{\nu_V}[K\,s_{A,j}].                       \tag{9}
\]
This uses original likelihoods and predictors at their true strengths. For $L^2(\nu_V)$ payoffs, integrability is enough for the differentiation step since in finite volume the ratios and derivatives of the tilted densities are locally bounded uniformly in $H$ at real parameters.

To compute score inner products on the original law, put $d\mu(H)\prod_xdh_x$ on the lifted real space and weight it by the terminal noise evaluated at $P(hH)$. The map $(H,h)\mapsto hH$ pushes this normalized probability to exactly $\nu_V$: for each fixed $h$, substitute $H'=hH$ using $\mu$ invariance. Hence $K$ and all score products in (9) are pulled back **together**, and every original inner product and $L^2$ norm is preserved.

Condition on $H$ and all $h$ outside $S$. The residual $h_x$, $x\in S$, are independent, with densities proportional to $\exp(t h_x\cdot A_x)$, using the same star formula as in §3. This step also works with repeated neighboring endpoints counted with multiplicity when individual stars still have no self-loop. With these conditioning data fixed, a target rotation at $x$ amounts to replacing $h_x$ by $\exp(-zX(v))h_x$ in that star weight. Its Haar normalization is constant; differentiating once gives $E[s_{x,v}\mid\mathrm{held}]=0$. The second derivative of the star exponent is $-|v|^2t h_x\cdot A_x$ since each incident link is acted on once. Differentiating the constant normalization twice and polarizing gives
\[
 E[s_{x,v}s_{x,w}\mid\mathrm{held}]
 = (v\cdot w)t E[h_x\cdot A_x\mid\mathrm{held}],
 \qquad E[s_{x,e_a}^2\mid\mathrm{held}]\le t\,d_x                      \tag{10}
\]
where $d_x$ counts all actual incident positive bonds, eight on the ordinary four-torus. Conditional independence, centering and orthogonality of the three coordinate axes imply that $s_{A,j}$ are pairwise orthogonal on the original posterior. Their squared norms are at most $\prod_{x\in A}td_x$. Products with zero norm give zero derivatives. Applying finite-dimensional Bessel projection to (9), in the complex Hilbert space of that posterior, proves
\[
 \boxed{\displaystyle
 \sum_{A\subset S}\ \sum_{j:A\to\{1,2,3\}}
 \frac{|\partial_{A,j}E_{\nu_V}K|^2}{\prod_{x\in A}td_x}
 \ \le\ E_{\nu_V}|K|^2.}                                               \tag{11}
\]
After omitting $A=\varnothing$, the right side may be replaced by $\operatorname{Var}_{\nu_V}K$. For the physical generators $-i\sigma_a/2$, the denominator becomes $\prod_x(td_x/4)$. Ordered distinct-site rotations commute. No factor of $|S|$ or $3^{|A|}$ multiplies the estimate. In this theorem the supports of the differentiation directions are the actual stars of the target. Each score evaluated inside the history includes all corresponding endpoint site and bond tags, fine path reads and branch data of its own actual predictions. Conditional independence in this argument concerns only the newly integrated real site gauge coordinates, never the underlying fine fields or predictors.

For example, at positive bare mass take scalar unit-vector tests on any fixed original cell-to-cell block of $G$, the canonical mixed leg $M^{-1}q^Tc^{-1}$, or the canonical contact $M^{-1}C_f^{-1}$. Their true history $L^2$ bounds follow from the deterministic endpoint bounds (3) of the pinned massive-history proof. With its $L=\prod_k 3^{j_k}$, $\alpha=\log(1+m/16)$, the respective right sides of (11) are at most $e^{-2\alpha d(z,y)}$ times the squares of $3+18/(mL)$, $6/(m\sqrt L)$, $2/m$. Thus the terminal score directions can be summed at all these orders at the same time as the endpoint exponential. For general original rows use their actual radii, reads and weights before taking the $L^2$ norm of the resulting payoff. An explicit terminal insertion requires all derivatives of that insertion under the ordinary product rule. A connected coefficient involving products of normalized moments requires the corresponding product and partition identities; (11) is directly for a single normalized expectation.

The all-order weights in (11) count derivative sites, and allow arbitrary separations among distinct marked stars. They control the square sum of site-gauge combinations of bond derivatives. A spatially summable hierarchy of independent one-bond derivatives, repeated same-site marks, an exponential cover/diameter price for all determining reads, and the full physical weighted connected source hierarchy remain open. In particular (7) obstructs any method relying on a volume-uniform total-variation bound for the *raw* complex normalized history on a fixed per-bond dense neighborhood. It leaves open complex regroupings and bounds for particular physical observables with cancellations.

## 5. One individual bond response and its next ordered bond derivative

Fix any actual terminal bonds $b,c$ (possibly equal) and a unit fundamental anti-Hermitian generator on each marked occurrence. They may be far from both endpoints of a physical source coefficient. Choose the site set $S$ to avoid *all endpoints* of these one or two bonds; the differentiation marks on $S$ still have the choices in (11). Write $X_b$ for left differentiation on that one bond, with its specified generator, and take $X_c$ outermost in $X_cX_b$. Put $K_t(V,H)=\Phi(t)^{-|E|}\exp(t\sum_e a_e)$. Define
\[
 u_b=X_b\log K_t,\quad U_b=X_b\log D=E_{\nu_V}u_b,\quad
 j_{cb}=X_c u_b,\quad L_b=u_b-U_b,
\]
and
\[
 L_{cb}=(u_c-U_c)(u_b-U_b)
         +j_{cb}-E_{\nu_V}j_{cb}-\operatorname{Cov}_{\nu_V}(u_c,u_b).
\]
The quotient rule gives $X_b(K_t/D)=(K_t/D)L_b$ and $X_cX_b(K_t/D)=(K_t/D)L_{cb}$. In particular the second derivative of $\log D$ is $E j_{cb}+\operatorname{Cov}(u_c,u_b)$. In the ordered chart the coincident $j_{cb}$ is $t\,\operatorname{tr}(B C V_b P_b^{-1})/2$ for inner generator $B$ and outer generator $C$. Distinct bonds have $j_{cb}=0$. Consequently $|u_b|\le t$, $|j_{cb}|\le t\,1_{b=c}$, $|\operatorname{Cov}(u_c,u_b)|\le t^2$, and
\[
 |L_b|\le2t,\qquad |L_{cb}|\le 5t^2+2t\,1_{b=c}.
\]
These estimates use no disjointness between either marked bond and the payoff's source endpoints.

For a rotation supported on $S$, every differentiated bond stays fixed. Hence the $u_b,u_c,j_{cb}$ at fixed original history stay fixed. All ordered derivatives of the scalar $\log D$ on these bonds are constant along that orbit: the one- and two-bond left perturbations commute with those site actions, and $D$ is gauge invariant on the perturbed real fields too. The displayed formulas therefore keep $L_b,L_{cb}$ fixed as functions of that target orbit, at each $H$. Differentiating the actual physical expectation and applying (9) gives $E_{\nu_V}[K L_b s_{A,j}]$ and $E_{\nu_V}[K L_{cb}s_{A,j}]$ for the respective site-marked bond jets. Applying the same orthogonal projection proves, for every real $V$,
\[
\begin{aligned}
 \sum_{A,j}\frac{|\partial_{A,j}X_b E_{\nu_V}K|^2}{\prod_{x\in A}td_x}
 &\le E_{\nu_V}|K L_b|^2 \le 4t^2 E_{\nu_V}|K|^2,\\
 \sum_{A,j}\frac{|\partial_{A,j}X_cX_b E_{\nu_V}K|^2}{\prod_{x\in A}td_x}
 &\le E_{\nu_V}|K L_{cb}|^2
 \le (5t^2+2t\,1_{b=c})^2 E_{\nu_V}|K|^2.                            \tag{12}
\end{aligned}
\]
The index $A,j$ has exactly the multiplicities of (11). From any maximal independent set on a simple torus, deleting at most four endpoints leaves an allowed set of size at least $|\Lambda|/9-4$. For positive mass and any unit cell-block test of a canonical physical payoff named after (11), its same endpoint exponential and constants multiply the explicit squared bond costs above. Thus (12) gives a volume-independent square sum of longitudinal mixed marks *on the fully integrated individual-bond response and its next individual-bond derivative*. These estimates hold uniformly over the locations of the one or two chosen bonds. Summing them with weights over all transverse bond positions or proving decay in their distances from the insertion requires additional control. An insertion explicitly reading the moving terminal bonds contributes its differentiated source terms by the product rule.

## Immutable suppliers

* Wilson–Majorana route calendar at $b_k=3^{j_k}$: repository commit cfdabc5d342474f46eaf425c24367afaa7c2d2e3, n1/research/october_recovery_20261125/ROUTE.md §§0–1. The physical single-step kernel and scalar are in 72cd7b4a952082f23555239bfa7ea9eef3b4bca4, n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md (1), (5), (8)–(10). The generated contacts and signed translation are in dcca26f87e9dd50114da3be53f0aa06591ec14cc, n1/research/cliff40_20261126/01/composed_kernel_and_gap.md (4)–(8), (11)–(13).
* Physical field and source normalization are in 82be13a88f2fc0b8f30fa39f2201da0fc538b63f, n1/research/stage30_20261124/wilson/ward/current_and_ward.md (1)–(5). At the specified PR input, actual_massive_history_tube.md, “Signed scalar and quadratic,” “A zero-free tube around every real retained field,” and (3) supply the real history positivity and the fixed-history endpoint estimates used here; all_active_haar_star_20261201.md §1 gives the single-step real quaternion star formula with orientations.
* October yang-mills-group/OpenAI-YM-20261028 at 3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean 36–79, 123–155 (including chosen and noise_mass), and YM/Branch/Covariant.lean 56–67 (covary, same-tag calculation) supply prediction, likelihood and normalized gauge noise.
* November yang-mills-group/OpenAI-QCD-20261104 at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, proof/YM/QCD/Garden/Shrine.lean 13–20 (Offer requires W, Fractal, Vital) and proof/YM/QCD/Rudder/Grove.lean 44–58 (price, span, paid, Fractal) require supported representatives and a summable price for their full path spans. Equations (7), (11) and (12) delimit two approaches to that actual C15 input. They do not supply those donor hypotheses or a critical scaling trajectory. The independent conditional inverse in #273 is not used.

