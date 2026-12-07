# B02: exact center-sector obstruction to bare boundary regression, and original-law orientation-memory reduction

Native canonical smooth SU(2) collar, physical Wilson β=4 log N, adjoint overlap full Pf and original AP. The positive multiboson comparison at bounded physical positive mass has the exact same center symmetry and fiber law; no changes to either cut. Results marked “oracle” use extra adjoint bulk information and are not claims about the true log-thickness buffer alone.

## Exact fundamental lift fiber and the missing bit

Project every fundamental link to its adjoint \(\bar U_\ell\in SO(3)\), and take any measurable reference SU(2) link lift \(\widehat U_\ell\). Let \(s_\ell\in\{\pm1\}\) be the actual relative signs. The candidate fundamental plaquette lifts for given adjoint data differ only by the sign \(\prod_{\ell\in\partial p}s_\ell\). The strict smooth collar is wholly inside a small ball around +I disjoint from its central negative. Thus each allowed adjoint configuration has a unique allowed plaquette lift for every plaquette. Consequently allowed link signs are a single affine coset of flat \(\mathbb Z_2\) 1-cocycles:
\[
 \delta s=\sigma,\qquad s\in s_0 Z^1(T_N^4;\mathbf Z_2).
\]
This is on the exact positive-weight support; configurations for which any prescribed plaquette has zero collar density have no conditional weight. The product Haar SU(2)→SO(3) double cover supplies equal sign counting weights, and actual Wilson/collar factors are identical over all eligible signs because the fundamental plaquette matrices themselves are identical. Adjoint Pf depends only on \(\bar U\). The same statement is exact after conditioning additionally on all multiboson fields, whose quadratic matrices also only read adjoint links. Thus the fiber is genuinely uniform, not an assumed flat-tail decomposition. Quotienting local center gauge transformations, its four torus holonomy bits \(H^1(T_N^4;\mathbb Z_2)\) are independently uniform, relative to any chosen measurable lift solution. Reflection does not change that spatial center action; AP is retained in adjoint factors and likewise unaffected.

Fix a spatial winding generator, e.g. x1. The global center sheet \(\mathcal C_1\) flips every x1-directed link through one spatial seam for all other coordinates and for **all time slices**. It leaves every fundamental plaquette product *unchanged*, not just its trace. It is an exact symmetry of the original probability and auxiliary extended law, acts within each half and its buffer, and commutes with the time reflection. A fundamental winding Wilson trace (or its sign) is odd. In particular every function of bare boundary plaquette energies, of even all fundamental plaquette matrices, or of all adjoint links and local bosons is center-invariant.

For any center-odd half observable F, including physically separated winding observables, let f(B)=\(E_{\widetilde\mu}[F\mid B]\) be the true full log-buffer conditional mean in the positive auxiliary construction. Equivariance gives \(f(\mathcal C_1 B)=-f(B)\); probability invariance makes this L²-orthogonal to every center-even regressor g of bare features. Exactly
\[
 \inf_g\|f(B)-g(C_{\rm bare}(B))\|_2^2=\|f(B)\|_2^2.
\]
Allowing singular N-dependent regressors or all center-even boundary features, not just small Lipschitz slopes, does not avoid this identity. For boundary-measurable F equal to the sign of one winding trace, \(f=F\) a.s. and both the prediction norm and irreducible regression error are one for every finite N. Trace zero has zero Haar measure (nontrivial real-analytic polynomial), and the actual positive densities are absolutely continuous. This is an exact counterexample to uniform bare-feature sufficiency, but it is boundary-local and does not itself meet a fixed physical distance requirement.

## Exact reduction for a spatial winding sign at physical temporal separation

Let \(\ell\) be a loop winding once in x1, contained at a fixed physical time strictly inside the positive half. Pick a homologous loop \(\ell_B\) at one of the positive-side boundary time slices within B, write \(F_\ell=\operatorname{sgn}\operatorname{Tr}U_\ell\), \(S_B=\operatorname{sgn}\operatorname{Tr}U_{\ell_B}\). Relative orientation \(\chi=F_\ell S_B\in\{\pm1\}\) is determined by adjoint data alone: it is invariant under the full allowed flat center fiber because homologous loops evaluate the same flat cocycle. Explicitly choose a connecting swept plaquette two-chain S (with mod-2 boundary the union of the two loops); then
\[
 \chi =
 \operatorname{sgn}\operatorname{Tr}\widehat U_\ell\,
 \operatorname{sgn}\operatorname{Tr}\widehat U_{\ell_B}\,
 \prod_{p\in S}\sigma_p .
\]
All factors are read from adjoint links on the chosen strip, with local plaquette sign σ determined by the actual collar. The expression is independent of the reference link lifts and of homologous connecting choices because an eligible sign lift exists. Thus it is a concrete adjoint orientation-transport observable through the slab, not an unobservable arbitrary gauge sign. With all adjoint links alone, \(E[F_\ell|\bar U]=0\) exactly; with all adjoint links plus the **single boundary center bit** S_B, \(F_\ell\) is predicted exactly at any separation. This oracle comparison isolates the missing bit but the oracle includes physically interior adjoint information.

In the actual full multiboson logarithmic boundary (not the oracle), the exact formula is
\[
 f_\ell(B)=S_B\,\eta(B),\qquad \eta(B)=E_{\widetilde\mu}[\chi\mid B].
\]
Here \(\eta\) is center-even by invariance, and
\[
 \inf_g\|f_\ell-g(C_{\rm bare})\|_2^2
 =\|f_\ell\|_2^2
 =E|\eta(B)|^2
 =E[\chi_1\chi_2\text{ from two independent positive interiors conditional on the same }B].
\]
The final statistic is an original-law quantitative experimental reduction, transferred at gauge marginal level uniformly relative for m=c/N; the two-boson conditional measure remains the exact positive auxiliary conditional. It cannot be inferred from plaquette smallness or real Pf magnitude alone. Continuum-scale nonvanishing of \(\eta\) or its agreement with the reflected side is separate. In particular bare features might suffice for this center-odd class only if all of its true conditional response disappears, not because the bare features capture the missing center degree.

For the rank-one positive-buffer restoration condition, use \(S_+(B)\) and \(S_-(B)=S_+(\Theta B)\) at reflected boundary loops. Then \(f(B)=S_+(B)\eta_+(B)\), \(f(\Theta B)=S_-(B)\eta_-(B)\). The product \(S_+S_-\) is itself an adjoint orientation computed on the microscopic strip crossing the native seam. The exact quadratic quantity to control is therefore
\[
 \|f-f\circ\Theta\|_2^2
 =E\!\left[\eta_+^2+\eta_-^2-2(S_+S_-)\eta_+\eta_-\right].
\]
This leaves room for continuum RP with a *nonzero* shared center response, provided the **center-covariant transports** agree across the reflected buffer. Announcing disappearance of all correlations is neither necessary nor implied. No original thermal bound on the physically separated adjoint orientation memory is established here; neither this reduction nor the boundary-local counterexample settles the continuum-separated class.

### Exact original-gauge lift and conditional-TV diagnostic
If an actual original-law joint extension is desired rather than the relatively close auxiliary one, put \(\mu^\star(dU,d\phi)=\mu_{\rm orig}(dU)\widetilde\mu(d\phi\mid U)\) with the very same positive Gaussian conditional fields as the multiboson comparator. Its marginal is exactly the native gauge law and \(r=d\mu^\star/d\widetilde\mu\) satisfies \(\|r-1\|_\infty=\varepsilon_N=o(1)\). Center symmetry and the exact uniform fundamental lift fiber hold in either extension (the additional density tilt is adjoint). For any gauge F the boundary-prediction comparison is quantitative:
\[
 \big\|E_{\mu^\star}[F|B]-E_{\widetilde\mu}[F|B]\big\|_{2,\widetilde\mu}
 \le \frac{2\varepsilon_N}{1-\varepsilon_N}\,\|F\|_{2,\widetilde\mu},
\]
by writing the first conditional expectation as \(E_{\widetilde\mu}[rF|B]/E_{\widetilde\mu}[r|B]\) and applying conditional Cauchy. The independent-two-interior estimator is exact for the auxiliary comparator as previously stated; the limited unconditional relative tilt preserves its measured boundary memory up to the explicit error without claiming exact conditional independence for \(\mu^\star\).

Moreover for the sign \(F_\ell=\pm1\), conditional interior coarse laws \(\nu_B,\nu_{\mathcal C_1B}\) that include this sign satisfy \(\mathrm{TV}(\nu_B,\nu_{\mathcal C_1B})\ge |\eta(B)|\): their expectations of \(F_\ell\) are opposite, and differ in magnitude \(2|\eta(B)|\). Thus any proposed center-blind feature reduction that identifies these two boundary records loses at least this true conditional discrimination. This TV comparison uses the spatial center partner, not the time-reflected partner \(\Theta B\), whose orientation transport can instead agree. For center-neutral local contractible-loop classes this exact symmetry obstruction does not by itself apply.

## Constructive algebraic repair: three shared reflection-fixed sign features

For each spatial winding generator j choose reflected loop pair \(\ell_{j,+},\ell_{j,-}\) in the same native cut buffer (or reflected two-cut pair if the convention exchanges the cuts), and set
\[
 S^*_j(B)=\operatorname{sgn}\big(\operatorname{Tr}U_{\ell_{j,+}}+
                                   \operatorname{Tr}U_{\ell_{j,-}}\big).
\]
These are gauge invariant, **pointwise fixed by time reflection**, and transform under the spatial center group \(\Gamma=(\mathbb Z_2)^3\) by their independent jth sign characters. The sum-zero locus is Haar-null: the sum is a real-analytic polynomial of link quaternions, and is nonzero near identity. Thus the three signs are well-defined a.s. in the exact original lifted and auxiliary laws, even when individually \(S_+(B)\ne S_+(\Theta B)\). Under the actual invariant law the triple is uniform independent of the full spatial-center-invariant sigma field (the group acts transitively on the eight sign outcomes and preserves invariant events).

For any complex half observable, decompose \(F=\sum_{\chi\in\widehat\Gamma}F_\chi\) by its usual finite character projection. This stays in the same positive-half physical support. Both ordinary marginal L² and the native reflected pairing split orthogonally by characters, since spatial center transformations commute with Θ and preserve probability. The true buffer conditional means obey the same character equations. Let \(S^*_\chi=\prod_j(S_j^*)^{\chi_j}\). Then
\[
 f_\chi(B)=S_\chi^*(B)\,h_\chi(B),
 \qquad h_\chi(B)=S_\chi^*(B) f_\chi(B)\text{ center-even},
 \qquad
 \|f_\chi-f_\chi\circ\Theta\|_2=\|h_\chi-h_\chi\circ\Theta\|_2 .
\]
The equality is exact since \(S_\chi^*\) is a real unit sign fixed by Θ. Therefore adding these **three binary reflection-fixed boundary features** repairs the algebraic missing-bit failure of any center-blind coarse regressor, without modifying cuts or requiring the center conditional response to vanish. The remaining targeted RG proof is to approximate the center-even amplitudes \(h_\chi\), including their possible adjoint orientation memory, by controlled smoothed center-even boundary data, rather than trying to fit the odd amplitudes directly from plaquette energies. None of the exact symmetry implies that this even response approximation holds, or estimates its thermal size.

For a truly separated winding physical test, any independently certified nonvanishing reflected correlation gives an immediate genuine bare-regression obstruction: by the exact conditional buffer formula and Cauchy,
\[
 \inf_g\|f_\chi-g(C_{\rm bare})\|_2^2=\|f_\chi\|_2^2
 \ \ge\ |\langle\Theta F_\chi F_\chi\rangle_{\widetilde\mu}|
 =|\langle\Theta F_\chi F_\chi\rangle_{\rm orig}|+o(\|F_\chi\|_{2,\rm orig}^2).
\]
Thus the outstanding separated lower bound can be attacked equivalently via a winding-sector two-time signal, an adjoint swept-strip memory, or a direct conditional response. The existing native sharp non-winding bump result does not supply such a bound. The new three-bit repair removes this algebraic boundary regression obstruction irrespective of whether any of those winding signals survive.
