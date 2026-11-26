# Excluded coarse absolute mass from the original tagged noise

This is a constructive condition for the missing \(q=\mu_{\rm c}(A^c)\) in [the admitted coarse-base argument](hit_stepdata_signed_normalizer.md). It uses the actual original finite absolute contour, not Haar acceptance frequency or a pure-plaquette proxy. It does not say the historical parameters or the physical predictor meet the condition.

## Exact law and the pinned coarse mask

Using original \(b=wP_-\), sample \(U\) from \(|b(U)|dU/Z_{\rm abs}\), then the actual tag \(t\) from `likelihood(U,t)`. Conditional on that pair, sample the coarse \(V_b\) independently across coarse bonds from the normalized StepData component noise with center \(Q_b=\mathrm{prediction}(U,t)_b\). Integrating \(U,t\) gives precisely \(d\mu_{\rm c}=Z_{\rm abs,V}dV/Z_{\rm abs}\) by Fubini; see the [original Block.lean tag product and noise readback](hit_prediction_historical_readback.md) and [a9013875 (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L85). This conditional independence of the *coarse noise* does not imply independence of predictions or of the resulting marginal coarse links.

The actual [Masks.lean Healthy test](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Masks.lean#L29-L41) excludes sites incident to plaquettes whose normalized chord exceeds the BudgetPoint threshold \(h\). Use the fundamental SU(2) chord \(\mathsf c(g)=(\mathrm{tr}[(g-I)^\dagger(g-I)]/2)^{1/2}\). Its square is twice the original price \(1-\Re\operatorname{tr}(g)/2\). Fix a comparison \(h_0<h\) for a strict chart margin on **the relevant coarse plaquettes**; do not change the original \(h\) or treat this narrower test as the original domain. If \(A\) also requires other legal history/source/regularity inputs, include a separate upper bound \(q_{\rm other}\) for failure of those inputs. This controls an admitted subset only if the declared \(h_0\) and other tests really imply admission for that history.

## Chart and penalty inequality

Let \(u>0\) and \(4u<h_0\). By telescoping unitary products, inverse invariance of the chord and the triangle inequality,
\[
 |\mathsf c(P(V))-\mathsf c(P(Q))|
 \le\sum_{b\in P}\mathsf c(V_bQ_b^{-1})
\]
for each coarse plaquette. If \(N_{\rm rel}\) is the number of distinct coarse bonds in those plaquettes, and \(p_\kappa(u)\) is a one-noise chord tail with \(\kappa=\beta\,\mathrm{penalty}\), then
\[
 q\le q_{\rm other}+q_{\rm pred}(u)+N_{\rm rel}p_\kappa(u),
 \qquad
 q_{\rm pred}(u)=\Pr_{|b|(U),\,t}[\max_P\mathsf c(P(Q))>h_0-4u] .
\]
The leaf selector/likelihood and predicted plaquette are the actual original ones. Conversely, for the \(h_0\) mask set the same absolute bad probability is at least
\[
 \Pr_{|b|(U),\,t}[\max_P\mathsf c(P(Q))>h_0+4u]-N_{\rm rel}p_\kappa(u).
\]
Do not use the latter as a lower bound for failure of a broader true domain unless its relevant predicate is known to require the \(h_0\) bound. It diagnoses failure of this particular narrow chart construction.

Under real coarse noise the variable \(W=V_bQ_b^{-1}\) has density proportional to \(e^{-\kappa\mathsf c(W)^2/2}\) relative to Haar, independent of the center. The standard single cap identity is 
\[
 G(v)=H(\mathsf c(W)\le v)=\frac{a-\sin a\cos a}{\pi},
 \quad a=2\arcsin(v/2),\quad 0\le v\le2.
\]
This is a cap around \(+I\), not the pair of caps in the adjoint-defect benchmark. Lower-bound the normalizer by its cap \(v=u/2\) contribution \(G(u/2)e^{-\kappa u^2/8}\). Since the numerator outside \(\mathsf c>u\) is at most \(e^{-\kappa u^2/2}\), \(p_\kappa(u)\le G(u/2)^{-1}e^{-3\kappa u^2/8}\). Accordingly, if independent original-law evidence gives
\(s_{\min}>q_{\rm other}+q_{\rm pred}(u)\), the sufficient strict check is
\[
 \kappa>\frac{8}{3u^2}
 \log\frac{N_{\rm rel}}
 {G(u/2)\,[s_{\min}-q_{\rm other}-q_{\rm pred}(u)]},
\]
with the trivial empty-bond case treated separately. This is a condition to verify at the **actual admitted parameters**, not permission to tune the original penalty or substitute a new chart. A sharper conditional one-plaquette invoice with four distinct links may use \(\lambda\in[0,\kappa]\) and its true gap \(d=(h_0-\mathsf c(P(Q)))_+\): the probability the noise chord sum exceeds \(d\) is at most
\(e^{-\lambda d^2/8}[Z(\kappa-\lambda)/Z(\kappa)]^4\), capped by 1, where \(Z\) is the same single-link Haar normalizer. This is Markov's inequality and \((\sum\mathsf c_b)^2\le4\sum\mathsf c_b^2\). It still must be integrated over the original tagged predictor law.

Increasing only the noise penalty at fixed predictor/body/tag law sends the noise chord to zero; the lower bound shows that predictor mass outside the chart with a positive gap cannot be eliminated by large penalty. If the actual cutoff history changes the underlying law or tag rules with the penalty, recompute that mass at every scale; no monotonicity or concentration outside the stated comparison follows. No actual values for the weighted predictor failure \(q_{\rm pred}\) or \(q_{\rm other}\) are supplied. Their absence, not the one-link SU(2) integral, is the first obstruction to using this bound for C15.
