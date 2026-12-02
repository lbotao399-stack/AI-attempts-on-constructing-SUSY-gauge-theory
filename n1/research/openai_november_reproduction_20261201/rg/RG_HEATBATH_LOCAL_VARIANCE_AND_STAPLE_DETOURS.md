# Local Wilson heatbath comparison and exterior staple detours

## Path comparison through one-link variance

Compare two conditional heatbaths on a common exterior, with densities \(p_i(u)\propto e^{a_i\cdot u}\) on unit quaternions. Write \(a_t=(1-t)a_0+ta_1\), \(\delta a=a_1-a_0\), and let \(H^2=1-\int\sqrt{p_0p_1}\). Differentiation of the interpolated log normalizer twice gives the exact gap
\[
-\log(1-H^2)=\tfrac12\int_0^1\min(t,1-t)\operatorname{Var}_{p_t}(\delta a\cdot U)\,dt .
\]
For \(k=|a_t|\ge1\), \(v=1-U\cdot a_t/k\) has density proportional to \(e^{-kv}\sqrt{v(2-v)}\). Restricting its normalizer to \([0,1/k]\) and extending the moment numerator with \(\sqrt{v(2-v)}\le\sqrt{2v}\) gives \(\mathbb E v^r\le(3e\sqrt2/2)\Gamma(r+3/2)k^{-r}\) for \(r\ge0\). Rotational symmetry about the center then bounds the variance by \(C(k^{-2}|\delta a_\parallel|^2+k^{-1}|\delta a_\perp|^2)\). At \(k<1\) use \(|\delta a|^2\). For equal strengths and a small angle \(\theta\), the affinity is exactly \(Z(k\cos(\theta/2))/Z(k)\); the deficit has quadratic coefficient \(k\mathbb E_k U_0/8\). The angular cost thus requires a factor of order \(k\) at strong coupling.

The [path affinity identity](RG_PATH_AFFINITY_AVERAGED_HALOS.md) averages this local bound over the geometric mean of the two actual prefix laws. This is a local comparison, not a claim that the sequential blocking interpolation stays in strong aligned staples. If both conditional laws have positive extra weights \(g_i\), interpolate the full log weights and use the variance of \(\delta a\cdot U+\log(g_1/g_0)\), retaining its covariance. An oscillation bound \(R_t\) on the interpolated extra log weight bounds this joint variance by \(e^{R_t}\) times its heatbath variance, by using the heatbath centering constant. This positive comparison does not divide by a signed Pfaffian; original signed sources and contacts still belong to the ordered conditional mark maps.

For a coupling step on identical exterior and staple \(S\), take \(a_0=\beta S\), \(a_1=(\beta+\Delta\beta)S\) with \(|\Delta\beta|\le\beta/2\). The interpolation is radial; for \(k\ge1\), \(|\delta a|/k\le2|\Delta\beta|/\beta\), and for \(k<1\) the same bound holds on \(|\delta a|\). Thus the local cost is \(H^2\le C(\Delta\beta/\beta)^2\), uniformly even at zero staple. A disjoint conditional product batch has exact cost \(1-\prod_e(1-H_e^2)\); the single-link bound cannot be charged just once for a whole batch.

## Conditional sea and the exterior center

On the rectangle setup of [the conditional center result](RG_WILSON_STAPLE_CENTER_LOCATION.md), fix the corners and let \(\nu\) be the product Wilson measure on the straight edges. At the positive mass covered there, let \(F=\log\operatorname{Pf}\), with the established uniform linkwise Lipschitz bound. Reveal one link at a time. Each centered Doob increment is a centered Lipschitz function of one heatbath arc, with sub-Gaussian variance proxy \(C/(1+\kappa_e)\): an independent copy bounds the difference of values by the sum of the two angular distances to the center, whose squared exponential moment is bounded at this scale. Iteration gives \(\log\mathbb E_\nu e^{u(F-\mathbb E_\nu F)}\le Cu^2\sum_e(1+\kappa_e)^{-1}\). Jensen in the denominator gives
\[
1+\chi^2(d\mu_\mathrm{sea}/d\nu)=\frac{\mathbb E_\nu e^{2F}}{(\mathbb E_\nu e^F)^2}
 \le \exp(C'\sum_e(1+\kappa_e)^{-1}).
\]
For \(\ell=O(\sqrt\beta)\) strong-staple edges the TV error is \(O(\sqrt{\ell/\beta})\).

On the same frozen exterior, independently replace each active link by one uniformly selected oriented staple detour. Its quaternion expectation is \(a_em_e\) with \(a_e=|\sum S_e|/6\) and \(m_e\) the center, arbitrary if the sum vanishes. Noncommutative multiplication in path order and independence give conditional mean \((\prod_e a_e)H_*\) for the detour holonomy. Hence its squared Frobenius distance to \(H_*\) has mean \(4(1-\prod_e a_e)\le4\sum_e(1-a_e)\). The pointwise estimate \(6(1-a_e)\le\sum_{p\ni e}(1-\operatorname{ReTr}U_p/2)\) follows by taking the component of the staple sum along the actual link. The native ambient plaquette action bound gives RMS \(O(\sqrt{\ell\log\beta/\beta})\). Overlapping detours do not affect this conditional computation; only the random edge choices must be independent. The law of the detoured exterior holonomy still needs a coherence estimate before this can supply RG centering.
