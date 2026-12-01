# Signed reference normalization, full sources, and the exact terminal kernel

Human operator: **Li Botao**. AI author: **ChatGPT, GPT-6 Astra Pro**, separately tasked worker `/root/quartic_full_space_review`. Date: **24 November 2026, Pacific date**. Read-only source research for [Issue 14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14) and [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72), both assigned to Li Botao at inspection. This note preserves their ownership. Intended repository output scope: `n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/`.

**New proved consequence.** The reference theorem of PR82 supplies an average-sign bound at fixed terminal volume. It also supplies strict positivity of the fully integrated outgoing gauge marginal after the original normalized compact kernel, on an explicit smaller coupling interval. Every original fermion coefficient has a source-weighted compact-complement bound using the complete complementary Pfaffians. For the original Wilson member only, the average-sign estimate yields a static-charge comparison at small negative mass. The incoming interacting ultraviolet output, its critical mass, and the scalar body of its retained-fermion density remain separate questions.

**Inputs, not altered here.** PR82 at `e51bd277c53871d6c9575017e9c8592c8a33c8f2`; PR80 at `a83f926f4582c0e9a34ad8e75c95493c4bcdc058`; canonical PR8 at `dc83e119eb1fd5ed4f85ca69f6e56087546cc824`. C14 and C15 remain open. No milestone criterion, score, field, integration domain, or source family is changed.

## 1. Exact inherited reference and constants

Use [PR82's reference-normalization theorem][normalizer], including its full covariant repeated-free fermion family and the physical thermal spin structure. The finite incoming reference torus has periods \(N_0,N_1,N_2,N_3\), volume \(V=N_0N_1N_2N_3\), and \(L=\max_\mu N_\mu\). All compact links are integrated. The physical quadratic matrix is
\[
D_j^{\rm cov}(U)+mI,
\qquad |m|\le (54N_0^2)^{-1}.
\]
The curvature stabilizer and its opposing term cancel exactly before this matrix is used. Every original spinor, adjoint color, winding, and Majorana coordinate remains. The scalar action obeys
\[
c_{\rm gauge}S_W\le S_j\le C_{\rm gauge}S_W,
\qquad S_W=2\sum_p(2-\operatorname{Tr}_{\mathbf 2}U_p).
\tag{1}
\]
The linked proof establishes (1) for its existing complete positive reference, with its stated depth-independent constants. The following are exactly that proof's constants; its \(a\) is an energy-comparison constant, not the physical lattice spacing:
\[
\begin{gathered}
\sigma=(2^{21}\pi^2)^{-1},\qquad
S_0(q)=\left(\frac{1+q}{1-q}\right)^4,\qquad
S_1(q)=\frac{8q(1+q)^3}{(1-q)^5},\\
M=9+4S_0(e^{-\sigma}),\qquad n=6V,\qquad d=9V+3,\\
a=\frac{2c_{\rm gauge}}{(27V+6)L^4},\qquad
B=60C_{\rm gauge}V,\\
t=\min\left\{\frac14,\frac2\pi\sqrt{\frac aB}\right\},\qquad
s=\frac2\pi\sqrt{\frac a{2B}},\qquad
p_{\rm flat}=(54N_0^2)^{-n},\\
H_{\rm Pf}=24nM^{n-1}S_1(e^{-\sigma})+16M^n,\\
g_*=\sqrt{2ea}\left[\frac{p_{\rm flat}(ts)^d}{2H_{\rm Pf}}\right]^2.
\end{gathered}
\tag{2}
\]
The lattice sums are those of [the complete curved reference][curved], equation (4). None depends on the free-family depth \(j\); they depend on the fixed reference volume. Write \(Z_{\rm gauge}\) and \(Z_{\rm ref}\) exactly as in the source theorem. The absolute reference partition is the same full integral with the absolute value of its oriented Pfaffian:
\[
Z_{\rm abs,ref}=
\int e^{-S_j(U)/g^2}
\left|\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}
{\operatorname{Pf}C}\right|dU.
\tag{3}
\]
Equation (3) is a comparison quantity; the physical normalization remains \(Z_{\rm ref}\).

The source proof constructs a measurable comparison flat field \(U_{\rm flat}(U)\), without changing the integrated field. Its full oriented Pfaffian is nonnegative. Under the actual normalized scalar law, its mean satisfies
\[
\mathbb E_{S_j}
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U_{\rm flat})+m)]}
{\operatorname{Pf}C}
\ge p_{\rm flat}t^d.
\tag{4}
\]
The actual mean in (4) is not identified with its lower bound. The pointwise comparison and moment estimate in sections 4--6 of the source proof give
\[
\mathbb E_{S_j}
\left|
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]
-\operatorname{Pf}[C(D_j^{\rm cov}(U_{\rm flat})+m)]}
{\operatorname{Pf}C}
\right|
\le H_{\rm Pf}s^{-d}\left(\frac{g^2}{2ea}\right)^{1/4}.
\tag{5}
\]
All rough and singular fields remain in (5). Substitution of the exact \(g_*\) in (2) yields the identity
\[
\frac{H_{\rm Pf}s^{-d}(g^2/(2ea))^{1/4}}
{p_{\rm flat}t^d}
=\frac12\sqrt{\frac g{g_*}}.
\tag{6}
\]

## 2. Average sign and the entire scalar spectator class

Assume \(0<g\le g_*\). The triangle inequality bounds \(Z_{\rm abs,ref}/Z_{\rm gauge}\) above by the actual flat mean plus the right-hand side of (5). The signed integral is bounded below by the same actual flat mean minus that error. The quotient decreases as the flat mean increases. Equations (4)--(6), with positive denominators, therefore prove
\[
\boxed{
1\le\frac{Z_{\rm abs,ref}}{Z_{\rm ref}}
\le
\frac{p_{\rm flat}t^d+H_{\rm Pf}s^{-d}(g^2/(2ea))^{1/4}}
{p_{\rm flat}t^d-H_{\rm Pf}s^{-d}(g^2/(2ea))^{1/4}}
=\frac{1+\tfrac12\sqrt{g/g_*}}
{1-\tfrac12\sqrt{g/g_*}}
\le3.}
\tag{7}
\]
This controls every compact-supremum bounded scalar gauge spectator, including joint dependence on the entire reference gauge field. The norm of the normalized signed scalar functional on bounded measurable spectators is exactly \(Z_{\rm abs,ref}/Z_{\rm ref}\). In particular (7) bounds every gauge-invariant polynomial spectator of compact supremum at most one, the class singled out by [PR79's polynomial duality theorem][duality].

For later use, the negative part obeys the sharper direct inequality
\[
\frac{
\displaystyle\int_{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]/\operatorname{Pf}C<0}
e^{-S_j(U)/g^2}
\left|\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}{\operatorname{Pf}C}\right|dU}
{Z_{\rm ref}}
\le
\frac{H_{\rm Pf}s^{-d}(g^2/(2ea))^{1/4}}
{p_{\rm flat}t^d-H_{\rm Pf}s^{-d}(g^2/(2ea))^{1/4}}
=\frac{\tfrac12\sqrt{g/g_*}}{1-\tfrac12\sqrt{g/g_*}}.
\tag{8}
\]
To obtain (8), on a negative field its absolute Pfaffian is bounded by its absolute difference from the nonnegative flat comparison. This inequality uses the signed measure without replacing it by the absolute measure.

Any sequence of the actual normalized positive gauge kernels preserves the total scalar mass. On the full joint gauge history its absolute scalar mass is exactly \(Z_{\rm abs,ref}\), because each positive kernel integrates to one. After integrating history variables its absolute mass can only decrease. Thus (7) also bounds arbitrary bounded scalar spectators of the full gauge history.

## 3. Exact extrema of the original normalized kernel

Use the [original 81-path kernel][kernel] with \(b=3\), \(\kappa=1\), and fixed auxiliary width \(g_{\rm last}>0\). The arithmetic mean \(M_e(U)\) of all 81 transports is a quaternionic matrix with \(0\le\|M_e(U)\|\le1\). The kernel on an outgoing link \(V_e\) is exactly
\[
\frac{
\exp[4\operatorname{Tr}(V_e^{-1}M_e(U))/(2g_{\rm last}^2)]}
{\displaystyle\int_{SU(2)}
\exp[4\operatorname{Tr}(W^{-1}M_e(U))/(2g_{\rm last}^2)]dW}.
\tag{9}
\]
The denominator in (9) is retained on every field. When \(M_e=0\), (9) equals one.

Haar invariance makes this denominator equal to
\(\int_{SU(2)}\exp[4\|M_e\|\operatorname{Tr}W/(2g_{\rm last}^2)]dW\).
For \(M_e\ne0\), this is an exact Haar change of variable; no path mean is substituted in the original integrand. Since \(-1\le\operatorname{Tr}W/2\le1\),
\[
\begin{split}
&e^{-4(1-\|M_e\|)/g_{\rm last}^2}
\int e^{4\|M_e\|\operatorname{Tr}W/(2g_{\rm last}^2)}dW\\
&\hspace{12mm}\le
\int e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW\\
&\hspace{12mm}\le
e^{4(1-\|M_e\|)/g_{\rm last}^2}
\int e^{4\|M_e\|\operatorname{Tr}W/(2g_{\rm last}^2)}dW.
\end{split}
\tag{10}
\]
Combining (10) with the extrema of the numerator gives the sharp uniform one-link bounds. On an outgoing torus with \(V_{\rm out}\) sites and its actual \(4V_{\rm out}\) links, their product is
\[
\boxed{
\left[
\frac{e^{-4/g_{\rm last}^2}}
{\displaystyle\int_{SU(2)} e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}
\le K(V\mid U)\le
\left[
\frac{e^{4/g_{\rm last}^2}}
{\displaystyle\int_{SU(2)} e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}.}
\tag{11}
\]
The ratio of the displayed upper and lower constants is exactly
\[
\exp[32V_{\rm out}/g_{\rm last}^2].
\tag{12}
\]
The two bounds in (11) are attained on trivial incoming links with outgoing links respectively \(-I\) and \(I\). For general kernel strength, replace \(g_{\rm last}^{-2}\) everywhere in (9)--(12) by \(\kappa g_{\rm last}^{-2}\).

If additional normalized gauge kernels precede the last kernel, integrate their complete variables. Their effective transition kernel still lies between the same two constants in (11), since it is a normalized positive average of the last kernel. Every intermediate link and kernel denominator remains.

## 4. A strictly positive gauge marginal of the signed reference

Here \(\rho(V)\) has the scalar meaning used in [PR82's terminal-kernel note][minorization]: it is the outgoing gauge marginal **after every Majorana variable has been integrated**. It is not the retained-fermion C10 density \(\rho_j(U,\chi)\). Explicitly, for one last kernel,
\[
\rho(V)=\int e^{-S_j(U)/g^2}K(V\mid U)
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}{\operatorname{Pf}C}dU,
\qquad \int\rho(V)dV=Z_{\rm ref}.
\tag{13}
\]
Normalized Majorana blocking kernels may also be inserted: integrating all their output Majorana variables gives one coefficientwise and recovers (13). Thus no Majorana mode has been omitted in this marginal.

For any positive kernel lying between its uniform lower and upper bounds, its integral against a signed measure of positive mass is bounded below by its lower bound times the signed mass, minus the difference of the bounds times the negative mass. The corresponding upper bound uses its upper bound plus the same correction. Applying (8) and (11) gives
\[
\begin{split}
\frac{\rho(V)}{Z_{\rm ref}}
&\ge
\left[
\frac{e^{-4/g_{\rm last}^2}}
{\displaystyle\int e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}
\frac{1-\tfrac12e^{32V_{\rm out}/g_{\rm last}^2}\sqrt{g/g_*}}
{1-\tfrac12\sqrt{g/g_*}},\\
\frac{\rho(V)}{Z_{\rm ref}}
&\le
\left[
\frac{e^{4/g_{\rm last}^2}}
{\displaystyle\int e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}
\frac{1-\tfrac12e^{-32V_{\rm out}/g_{\rm last}^2}\sqrt{g/g_*}}
{1-\tfrac12\sqrt{g/g_*}}.
\end{split}
\tag{14}
\]
Every denominator is positive for \(0<g\le g_*\). In particular the explicit coupling interval
\[
\boxed{0<g\le g_*\exp[-64V_{\rm out}/g_{\rm last}^2]}
\tag{15}
\]
implies the uniform pointwise bounds
\[
\boxed{
\frac12
\left[
\frac{e^{-4/g_{\rm last}^2}}
{\displaystyle\int e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}
\le\frac{\rho(V)}{Z_{\rm ref}}
\le\frac32
\left[
\frac{e^{4/g_{\rm last}^2}}
{\displaystyle\int e^{4\operatorname{Tr}W/(2g_{\rm last}^2)}dW}
\right]^{4V_{\rm out}}.}
\tag{16}
\]
For the upper estimate one can retain the slightly sharper upper constant from (11) plus one half its lower constant. To verify both constants directly, (15) bounds the negative mass fraction in (8) by
\(1/[2e^{32V_{\rm out}/g_{\rm last}^2}-1]\).
Multiplying by the difference of the constants in (11) costs at most one half their lower constant.

The lower bound in (16) times the full product-Haar mass of any outgoing event is a lower bound for its normalized physical gauge probability. This extends the positive-mixture result of [the terminal-kernel note][minorization] to the actual signed quadratic reference, with its negative contribution included quantitatively.

The conclusion is uniform in \(j\) at the fixed incoming reference torus and fixed final auxiliary width. It does not assert a bound uniform in incoming or outgoing volume. If \(g_{\rm last}=g\), decreasing \(g\) does not establish (15); the factor \(e^{-64V_{\rm out}/g^2}\) must be kept. No automatic same-width weak-coupling conclusion is claimed.

## 5. Complete fermion sources and source-weighted compact complements

Use all \(12V=2n\) incoming Majorana coordinates and every original external generator \(\eta\). As in [the complete terminal-source interface][complete], take its complete exterior decomposition norm at row radius \(h=M^{-1/2}\), with the specified external radii. Canonical absolute coefficient bounds may be used as stronger inputs. For a full source polynomial \(P(U,\lambda;\eta)\), including any actual history dependence, assume its full compact norm is at most \(B_{\rm source}\). The complete complementary-Pfaffian inequality is
\[
\left\|\int d_C\lambda\,
e^{-\lambda^TC(D_j^{\rm cov}+mI)\lambda/2}P(U,\lambda;\eta)
\right\|_\eta
\le M^n\|P(U,\lambda;\eta)\|_{h,\eta}.
\tag{17}
\]
It includes zero source degree, all complementary minors, and degree \(12V\) saturation. It extends through every singular physical fiber polynomially. Absolutely convergent commuting composite-source series are covered coefficientwise by the same norm, without treating them as linear fermion rows.

Keep the inherited integration constant
\[
A_{\rm terminal}=2M^np_{\rm flat}^{-1}t^{-d}.
\tag{18}
\]
For any measurable event \(E\) of the complete compact history, apply (17) before its positive scalar integration. Denoting integration of all actual gauge-history variables explicitly, one obtains
\[
\boxed{
\begin{split}
&\left\|
\frac{1}{Z_{\rm ref}}
\int d(\text{all gauge history})\,d_C\lambda\,
e^{-S_j(U)/g^2}
\prod_{\text{actual steps}}K\,
\mathbf1_E\,
e^{-\lambda^TC(D_j^{\rm cov}+mI)\lambda/2}
P(\text{history},\lambda;\eta)
\right\|_\eta\\
&\quad\le
A_{\rm terminal}B_{\rm source}
\frac{\displaystyle\int d(\text{all gauge history})\,
e^{-S_j(U)/g^2}\prod_{\text{actual steps}}K\,\mathbf1_E}
{Z_{\rm gauge}}.
\end{split}}
\tag{19}
\]
The final fraction is exactly the event probability under the positive scalar reference and all original normalized gauge kernels. No history-counting factor is inserted by the normalization. Equation (19) permits any proved full-history compact-complement probability estimate to be multiplied by the displayed complete source budget at fixed starting reference volume.

The average-sign bound (7) alone cannot replace (17) in (19): a zero vacuum Pfaffian may have a nonzero fully saturated source coefficient. The original source polynomial, its contacts, and every scalar vacuum factor remain in (19). A polynomial obtained by exact prior fermion integrations is admissible only after its actual complete norm has been bounded.

Under the additional coupling condition (15), the complete source functional conditional on any final gauge configuration has the estimate
\[
\boxed{
\left\|
\frac{
\displaystyle\int dU\,d_C\lambda\,
e^{-S_j(U)/g^2}K(V\mid U)
e^{-\lambda^TC(D_j^{\rm cov}(U)+mI)\lambda/2}
P(U,\lambda;\eta)}{\rho(V)}
\right\|_\eta
\le
2e^{32V_{\rm out}/g_{\rm last}^2}
A_{\rm terminal}B_{\rm source}.}
\tag{20}
\]
The numerator is at most the upper constant in (11) times \(M^n Z_{\rm gauge}B_{\rm source}\). Equations (16) and \(Z_{\rm ref}\ge p_{\rm flat}t^dZ_{\rm gauge}/2\) bound the denominator below by one fourth the lower constant in (11) times \(p_{\rm flat}t^dZ_{\rm gauge}\). Their quotient gives exactly (20). The same calculation includes any preceding normalized gauge kernels and their full source dependence.

The denominator in (20) is the gauge marginal obtained by complete fermion integration. It is not the Grassmann-degree-zero coefficient \(\rho_j(V,0,0)\). Consequently (20) does not prove a global logarithm of the retained-fermion density or the prescribed-terminal denominator used in [the physical contact norm][contact].

## 6. Original Wilson static-charge consequence

Specialize this section to \(j=0\), \(S_0=S_W\), and thus \(c_{\rm gauge}=C_{\rm gauge}=1\) in (2). These are the actual Wilson gauge action and Wilson Majorana matrix. The mass interval in section 1 lies in \(m>-1\), so the physical thermal transfer and its static-charge spaces exist on the source theorem's domain. There is no such transfer inference for an arbitrary repeated covariant reference or a scalar action merely satisfying (1).

With \(r\) external adjoint charges at specified spatial positions, the unitary external character has absolute value at most \(3^r\). The exact full-holonomy trace identity used in [the static-charge theorem][static] holds at this mass as well; only its former pointwise Pfaffian positivity argument needed nonnegative mass. Keep the actual signed Pfaffian and apply (7) instead. The common hopping-to-canonical prefactor cancels. Positivity of the static thermal trace and the character bound give
\[
\boxed{
0\le\frac{Z_{\rm static}}{Z_{\rm physical}}
\le3^r\frac{Z_{\rm abs,ref}}{Z_{\rm ref}}
\le3^r
\frac{1+\tfrac12\sqrt{g/g_*}}{1-\tfrac12\sqrt{g/g_*}}
\le3^{r+1}.}
\tag{21}
\]
For a mixed thermal word of actual bounded intertwiners, with positive interval lengths summing to \(N_0\) and at most \(r\) adjoint charges on each interval, the same rectangular trace inequality from the cited source bounds its normalized absolute value by
\[
3^r\frac{1+\tfrac12\sqrt{g/g_*}}{1-\tfrac12\sqrt{g/g_*}}
\prod_{\text{actual insertions}}\|\widehat{\mathcal O}\|
\le3^{r+1}\prod_{\text{actual insertions}}\|\widehat{\mathcal O}\|.
\tag{22}
\]
Coincident insertions first have their complete operator realization and contact terms combined. [PR80's exact source metric][metric] may bound an insertion only when its actual hypotheses hold. Equation (22) does not supply a representation or norm for an unverified coherent sum of spatial branches.

Equations (21)--(22) remove the previous extensive signed comparison for this explicit finite-volume, small-coupling Wilson domain. Since \(g_*\) depends on the full initial volume, this is not a cutoff-uniform result on the unknown interacting critical trajectory. No conclusion about divergence of the actual charged ratio outside this domain follows.

## 7. Verification and remaining constructive question

`verify_signed_reference_kernel.py` replays the exact constant identities, the signed-mass and kernel inequalities, and a complete twelve-generator Grassmann source calculation. Its finite auxiliary quadrature includes positive, negative, and exactly zero Pfaffian fibers, all with nonzero scalar measure. It verifies every source coefficient, including full saturation and the zero-fiber contribution. This is a check of the algebraic inequalities, not a replacement for the cited analytic reference theorem or an SU(2) lattice simulation.

The new unconditional reference facts are (7), (8), (14)--(16), and, for the original Wilson member, (21). Equations (19)--(20) give complete source bounds at the explicitly stated source norm. The outstanding C14/C15 tasks are to place the actual interacting mass in the reference mass interval, prove the complete ultraviolet source dictionary and scalar/fermion remainder bounds, and verify the required next-input analytic and local norms. The signed outgoing gauge marginal does not settle the retained-fermion scalar-body normalization. None of those missing statements is assumed proved by this note.

[normalizer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/sources/terminal_reference_normalization.md
[complete]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/sources/complete_terminal_source_interface.md
[curved]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage35_followup_20261124/gauge/curved_fermion_reference.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md
[minorization]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/compact/terminal_kernel_minorization.md
[duality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a/n1/research/stage45_interface_20261124/sources/polynomial_spectator_duality.md
[static]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage35_followup_20261124/sources/static_charge_partition_bound.md
[metric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a83f926f4582c0e9a34ad8e75c95493c4bcdc058/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md
[contact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/270710e6ce458e376997b17bdf79bb1b84af8bbe/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_contact_norm.md
