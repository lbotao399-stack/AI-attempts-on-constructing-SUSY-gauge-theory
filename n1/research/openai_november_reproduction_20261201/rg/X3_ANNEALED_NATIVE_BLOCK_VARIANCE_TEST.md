# Annealed native AP test: coarse block martingale and the exact signed complement

The following supplies a quantitative condition for annealing neighboring retained profiles in the *original* gauge law; it does not assert the needed conditional couplings have already been proved. It is applicable to coarse/flowed functions of all fine links, and does not replace the original measure by an independently sampled block model or freeze its complement.

## Actual conditional metric coupling and variance

For the full Pfaffian define \(\nu_{\rm abs}=Z_{\rm abs}^{-1}e^{-S_W}|\operatorname{Pf}|\,dU\), and retain the actual sign \(\sigma(U)\). Disintegrate \(\nu_{\rm abs}\) by native coarse or flowed readouts \(X_1,\ldots,X_J\); the readouts may depend on all fine links. Revealing one readout at a time does not condition any unused fine link to a reference value. Let \(F(U)\) be a Hilbert-valued observable of the full fine history: e.g. a pair of total and selected-arc effective log sums, or the singular-weighted Schur comparison plus source errors on a hard-inverse regular patch. For a fixed past \(p=x_{<j}\) let \(\nu_{p,x}\) denote the actual full fine law after revealing \(X_j=x\). Suppose there exists a coupling \(\pi_{p,x,y}\) of \(\nu_{p,x},\nu_{p,y}\) with
\[
 \left(\int\|F(U)-F(V)\|^2\,d\pi_{p,x,y}\right)^{1/2}
       \le L_j(p)\,d_j(x,y).
\]
No Markov property, conditional independence or common Gibbs normalization between \(x,y\) is assumed. Orthogonal Doob increments, followed by Jensen on this *same conditional* coupling, prove
\[
 \mathbb E\|F-\mathbb E(F\mid X_{1:J})\|^2 + 
 \frac12\sum_{j=1}^J\mathbb E\!\iint\!
       \big\|\mathbb E(F\mid p,x)-\mathbb E(F\mid p,y)\big\|^2 d\nu(x\mid p)d\nu(y\mid p)
 =\mathrm{Var}_{\rm abs}(F),
\]
and hence an upper bound by the unresolved final fine variance plus \(\tfrac12\sum_j\mathbb E[L_j(p)^2 d_j(X_j,X'_j)^2]\) with conditionally independent \(X_j,X'_j\). If \(F\) is a function of retained profiles the fine term is exactly zero. If not it must itself be controlled (e.g. using the full conditional Stein/conditional Poincare bound), not thrown away. Likewise the formula gives the conditional variance inside any earlier filtration event by starting there.

A usable neighboring-profile test: take the block metric as scaled HS or RMS fine-link transport. For a scalar exact planar drive \(s_t=\log(1+m+w_t)\), a dimensionless coarse cell mean of \(k\) thermal link responses has sampled gradient size \(O((\beta k)^{-1/2})\) in the unnormalized product metric if the individual derivative is \(O(\beta^{-1/2})\); a genuine conditional Poincare constant \(C/\beta\) then gives variance \(O((\beta^2 k)^{-1})\) per response. This follows by summing the \(k\) squared gradients including the \(1/k^2\) factors. If profile transport to a cell at separation \(r\) has an actual summable \(\ell^1\) coupling envelope, the Lipschitz cost for **total and selected arc** log sums increases only by the corresponding row/column total, and the total quadratic budget is \(O(N/(\beta^2 k))\). Thus \(k\gg N/\beta^2\) suffices for \(o(1)\) dimensionless fluctuations; \(k\asymp N/\beta^2\) is only an \(O(1)\) budget and needs constants or a nontrivial large-window test. This gradient estimate is a sufficient structural model to check after actual gauge flow/transport. It is not a claim that a generic non-Abelian shape is already an arithmetic mean or that the actual physical conditional Poincare/coupling has the stipulated constant.

## Hard Schur and two-source gradient check for a non-Abelian retained statistic

Work on a genuinely regular AP hard block \(H\), along actual gauge-covariant paths, conjugating the projection/frame as necessary before taking differences. Let \(E=\Sigma^{-1/2}U^\dagger(S-S_0)V\Sigma^{-1/2}\) as in X3_NATIVE_BLOCK_AP_SPECTRAL_TEST.md. With dots denoting a native link or flowed-zone directional derivative and the reference singular weights held fixed, the exact derivative that a coupling must bound is
\[
 \dot S=\dot A-\dot B H^{-1}C-BH^{-1}\dot C+BH^{-1}\dot H H^{-1}C.
\]
Here \(A,B,C,H\) already include AP boundary and transported projection motion. The exact source gradients follow from \(d=l_HH^{-1}r_H\), \(L=l_L-l_HH^{-1}C\), \(R=r_L-BH^{-1}r_H\) with \((H^{-1})^\cdot=-H^{-1}\dot HH^{-1}\); in particular the hard contact \(d\) is still part of the test. Integrating these **weighted** directional derivatives over a coupling path bounds the preceding \(L_j\). A safe Hilbert choice is to include \(E\) in HS norm, since it bounds its op norm, and rescale \(d,L,R\) by the reference current as in the previously derived Schur criterion. To claim a finite hard-axis fluctuation bound by Stein, the entire comparison path or its complement must be specified; bounding an interpolation only inside \(H\)-regular fields does not certify arbitrary interpolations or moments through fermion zeros.

## Keep the original signed numerator: no transfer from a bare normalization

Let \(N(U)\) be the original Pfaffian-minor mark numerator; use \(T=N/\operatorname{Pf}\) only away from zeros. Suppose in a measurable good set \(G\) the above weighted defects and means prove \(\Re T\ge s_N>0\) and \(\sigma=+1\), for example from a Pf-positive continuation of the actual AP reference. Then without any inverse estimate on the complement,
\[
 \Re\!\int e^{-S_W}N \ge Z_{\rm abs}\big[s_N\,\nu_{\rm abs}(G)
                                  -\mathbb E_{\rm abs}(|T|1_{G^c})\big].
\]
The second term means the actual absolute minor integral divided by \(Z_{\rm abs}\), so no inverse at a Pf zero is needed. A sufficient complement condition is a direct uniform \(L^{1+\epsilon}(\nu_{\rm abs})\) estimate, yielding \( \|T\|_{1+\epsilon} \nu_{\rm abs}(G^c)^{\epsilon/(1+\epsilon)}\); alternatively estimate absolute minor integral directly, retaining its own normalization. Never assume an \(L^2\) bound for \(T\) without a separate proof: near a transverse simple Pf zero and a nonvanishing minor, the weighted square has a logarithmic divergence. Divide only by the original signed partition (and state its sign/nonzero bound where needed). The conditional versions use the same exact identity with that true normalizing factor.

For an exact positive reflected planar history, absence of a complement is allowed and one can prove a simpler bound without any moment of the inverse. Let \(A=\sum_{[s,t]}\log a_j\) and \(B=\sum_{j}\log a_j\) at one *fixed* mass. The true normalized color/spin source amplitude has \(T=f_t f_s e^{-A}/(1+e^{-B})\). Means \(|\mathbb E A|+|\mathbb E B|\le C\) and \(\mathrm{Var}A+\mathrm{Var}B\le K\) suffice for a uniform positive annealed lower bound, applying Chebyshev and then restricting to \(|A|,|B|\le C+2\sqrt{1+K}\). No independence of arcs is used. To bound the annealed reading above rather than just below, an exponential moment or direct signed numerator comparison is required. The paired counterexample separately displays the failure of merely measuring the total log sum.


## Translation-orbit Jensen bypasses arc variance for a lower bound in the scalar coherent class

The preceding paired counterexample is a pointwise/rate obstruction, not an obstruction to the **annealed lower** bound when the original measure actually averages a complete orbit. For a scalar history with physical mass fixed, write \(B=\sum_t s_t\), \(A_t=\sum_{j=0}^{\ell-1}s_{t+j}\) periodically and \(\ell=t_{\rm sink}-t_{\rm source}+1\). On a full time-translation orbit \(\frac1N\sum_t A_t=(\ell/N)B\) identically. If the genuine local source products on its translates are uniformly at least \(c\beta^{-3}\), the complete exact marked relative reading averaged over the orbit satisfies
\[
 \frac1N\sum_t T(\tau^t U)\ \ge\
 c\beta^{-3}\frac{\exp(-(\ell/N)B)}{1+\exp(-B)} .
\]
This is Jensen on the actual exact AP product, not a replacement by the expected drive for individual fields. In particular only bounded total log mass is enough for an **orbit-annealed lower bound**; arc control is still needed for upper bounds, concentration, a specified non-invariant conditional or a noncommutative matrix continuation. The equal-action paired example can increase the averaged current instead of decreasing it.

This orbit average exchanges freely with integration in the actual full gauge law on every measurable translation-invariant family: the Wilson weight and full oriented AP Pfaffian are translation invariant. For the latter the physical shift uses AP wrap signs and conjugates the ordinary Wilson Dirac operator; the congruence determinant on Majorana fields is a fixed sign independent of the gauge background, and at the nonzero free Pfaffian it is \(+1\). Thus orbit averaging does not phase-quench or change measure. In the positive-Pf coherent class one can use the averaged lower bound directly on each fully retained orbit. For measurable perturbation families, it is enough to control the **orbit-averaged** Schur errors (e.g. after weighted integration) relative to the orbit lower bound; no need for a uniform error comparison against the exponentially screened translate. For generic signed orbit families or where the scalar reduction is only approximate, keep the signed complement inequality above with the original polynomial source; the exact Jensen bound is not asserted for arbitrary noncommuting AP products.
