# The literal terminal noise excludes global uniformly scaled charts at the signed pole

Keep exactly the fixed-depth original-path history used in
lattice-chiral-rg/su2_finite_depth_stress_transport.md. Let \(N\) be the
input linear size, \(L\) the fixed total blocking ratio, \(\beta=4\log N\)
the input stiffness, and \(\kappa\asymp\beta\) the last SU(2) noise
stiffness in the convention \(e^{-\kappa(1-\cos\theta)}\). Use the original
AP seam, bare \(m=-b/\beta\) for fixed \(b>0\), and signed \(Z_m>0\).
Write \(\Omega_\theta=\{V : \theta(V_p)\le\theta \text{ for every terminal plaquette }p\}\),
where \(\theta(U)=\arccos(\Re\operatorname{tr}U/2)\).

**Claim.** Fix \(0<q\le5/2\) and set
\(\theta_N=\sqrt{2q\log\beta/\kappa}\). The original saturated,
\(Z_m\)-normalized contribution on \(\Omega_{\theta_N}\) to any
polynomially bounded terminal test is \(O(N^{-s})\) for every fixed \(s\).
The same holds for an original fixed-degree stress coefficient bounded
by a polynomial times a fixed finite sum of undivided cofactor comasses.
A global chart in which all rooted links have angle at most
\(\theta_N/4\), even after a gauge transformation, implies \(\Omega_{\theta_N}\)
by the triangle inequality. This is not a statement about a fixed
unscaled terminal chart.

## Exact compact history

Condition on the whole upstream gauge history and last site and bond tags.
The actual October kernel, primary YM/RG/Block.lean, defines
StepData.noise as a product of normalized functions of \(V_eQ_e^{-1}\);
StepData.density mixes these products with actual normalized likelihoods
(StepData.chosen and StepData.noise_mass). Hence the variables
\(V_e Q_e^{-1}\) are conditionally independent with density
\(f_\kappa(g)=z_\kappa^{-1}e^{-\kappa(1-\cos\theta(g))}\)
relative to probability Haar. Neither predictors nor tags need lie in a
smooth chart.

Greedily pack at least \(c_LN^4\) edge-disjoint terminal plaquettes; each
plaquette has bounded edge incidence, and \(L\) is fixed. Leave one link
in each chosen plaquette random and fix all the other output links.
Conditional on these choices, the chosen plaquette products are independent
left-right translates, possibly with inversion, of the centered noise.
For any translate of an angle cap, its \(f_\kappa\)-mass is at most the
centered cap mass. Indeed layer-cake decomposes \(f_\kappa\) into nested
centered cap indicators, and each intersection has measure at most the
minimum of the two individual measures, attained for concentric caps.
Bi-invariance and inversion give the required reduction for both
plaquette orientations. Therefore uniformly in the previous history,
\[
 K_{h-1}(U_{h-1},\Omega_\theta)
 \le (1-p_\kappa(\theta))^{c_LN^4}
 \le \exp[-c_LN^4p_\kappa(\theta)],
 \qquad
 p_\kappa(\theta)=\int_{\theta(g)>\theta} f_\kappa(g)\,dg.
\]

For \(\kappa^{-1/2}\le\theta\le\theta_0\), with fixed small \(\theta_0\),
integrate the radial density on \([\theta,\theta+1/(\kappa\theta)]\).
Here \(\sin x\ge c\theta\) and
\(\kappa(1-\cos x)\le\kappa x^2/2\le\kappa\theta^2/2+3/2\).
The normalization satisfies \(z_\kappa\le C\kappa^{-3/2}\) by
\(\sin x\le x\), \(1-\cos x\ge 2x^2/\pi^2\) and radial Haar density
\((2/\pi)\sin^2 x\). Hence
\[
 p_\kappa(\theta)\ge c\sqrt{\kappa}\,\theta e^{-\kappa\theta^2/2},\qquad
 p_\kappa(\theta_N)\ge c_q\sqrt{\log\beta}\,\beta^{-q}.
\]
The square root of \(\log\beta\) is decisive at \(q=5/2\).

## Restore the original signed normalization once

Under full retained Grassmann saturation the exact original-path identity
restores the original fine Wilson–Majorana Pfaffian. The fully
saturated physical fine stress coefficient also depends only on fine links,
apart from the explicit tag/noise test if one is inserted. Thus the
\(Z_m\)-normalized signed integral of \({\bf1}_{\Omega_\theta}B(U,V)\)
has modulus bounded by
\[
 \|B\|_\infty\exp[-c_LN^4p_\kappa(\theta)]\,Z_{\rm abs}(m)/Z_m.
\]
Use the established adaptive spatial lift:
\[
 Z_{F_j}/Z_m\le (C/|m|^3)^j
                     \exp[C(N|m|+N^4|m|^{5/2})].
\]
The same conditional probability bound acts on each absolute
source-coefficient integral. This is valid at Pfaffian zeros because
\(F_j\) bounds undivided coefficients, and no division by any fixed-field
Pfaffian is made. Gauge stress derivatives of the original local action
have polynomial deterministic norms, and Majorana stress rows use the
original finite-degree cofactors, so both are included in this
fixed-degree statement. The exponent
\(-c_qN^4\sqrt{\log\beta}\,\beta^{-q}\) dominates the actual signed
normalization budget \(O(N^4\beta^{-5/2}+N/\beta)\), including at the
endpoint \(q=5/2\). This holds at either fixed physical time separation
and after any fixed polynomial engineering rescaling. It does not
automatically bound connected terms in which the indicated restriction
appears in neither factor.

For a fixed unscaled angular radius, the packing argument supplies only
a terminal cap estimate with an exponentially small single-plaquette
outside parameter in \(\beta\), and the existing upper bound on
\(Z_{\rm abs}/Z_m\) does not settle that case. The claim excludes a
global replacement by charts at uniformly scaled weak-field radius
(including the stated logarithmic enlargement), not a local/rooted
chart or the full fixed-chart conditional body estimate. It is a
restriction on a terminal-history strategy, not a positive two-separation
shear lower or score.

## Mandatory rough-plaquette count within this threshold

Let \(R_N\) count the chosen edge-disjoint plaquettes with angle
\(>\theta_N\), and \(M\ge c_LN^4\) be their number. Under the same
conditional histories the Bernoulli variables are independent with
possibly different success probabilities, each at least \(p=p_\kappa(\theta_N)\).
For \(s=\log 2\) their conditional negative moment satisfies
\(\mathbb E[e^{-sR_N}]\le(1-p/2)^M\), so
\[
 \Pr(R_N\le Mp/2)\le
       \exp[-(1-\log 2)Mp/2].
\]
This event too has superpolynomially small fully saturated signed and fixed
source-degree **absolute** budgets at the original pole. Thus not merely
an isolated rare failure of one link: a proof that discards terminal
histories with more than \(o(N^4\sqrt{\log\beta}\,\beta^{-q})\) rough
plaquettes in this packed family discards the original signed vacuum
mass \(1-o(1)\). This necessity uses only the indicated choice of
threshold and last physical noise. It does not force sparsely anchored
observations to hit those plaquettes, and places no sign on the individual
stress pairings.

## Exact innovation conditioning is a different, sign-free operation

For a tag-augmented history one can instead use the innovations
\(R_{i,e}=U_{i+1,e}Q_{i,e}^{-1}(U_i,t_i)\). A bounded test of just the
innovations on finitely many fixed stages has the product-noise expectation,
independent of the input fine field and hence independent of its original
signed Pfaffian and **all** fine original shear coefficients. This follows
by the Haar-preserving change \(U_{i+1,e}=R_{i,e}Q_{i,e}\) at each stage:
the radial innovation law is the normalized same product, and all
conditional tag likelihoods sum to one given the preceding state.
Induction gives independent innovation laws across stages even though the
predictors at later stages depend on earlier innovations. Tag augmentation
must be retained when defining the event. Conditions on class angles are
gauge invariant by conjugation at the appropriate endpoints.

Consequently for an event \(E\) of deterministic innovation angle
coordinates with probability \(p(E)>0\), the original fine two-shear
coefficient computed in the conditional tag-augmented integral over \(E\),
divided by \(p(E)Z_m\), equals its unconditional original coefficient
exactly, at either separation. This holds directly for undivided fine
source polynomials and does not charge \(Z_{\rm abs}/Z_m\), even if \(E\)
is exponentially rare. One can also use a fixed-cardinality collar at
the *last* stage selected using that stage's upstream history but not
its innovations, because its radial probability stays history
independent.

The innovation restriction does not make the actual terminal holonomies
small: \(Q_{i,e}\) may already be rough. The law of the terminal retained
fields and its conditional stress maps change after innovation
conditioning. Thus a theorem proved in the restricted innovation
representation must carry its exact conditional kernels and stress
matching before it can be used; it is not the unrestricted fixed-chart
theorem and no denominator estimate for arbitrary terminal observables
follows. The distinction identifies a way to retain exact fine signed
normalization in a future local-chart proof without claiming that proof.
