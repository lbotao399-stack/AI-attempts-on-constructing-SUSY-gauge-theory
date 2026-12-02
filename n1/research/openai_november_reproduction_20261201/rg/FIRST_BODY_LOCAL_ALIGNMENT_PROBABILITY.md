# A true local alignment probability in the positive first-shell law

Use the original normalized positive first-shell body before retained Majorana integration, on compatible tori and within the mass cap where the [first lifted fluctuation](../../cliff40_20261126/01/composed_kernel_and_gap.md) has its volume-uniform positive gap. Normalize the joint law on fine links, tags, and output \(V_1\). Summing normalized tags and output noise gives the exact \(U\) marginal proportional to \(e^{-\beta E}P_L(U)\), with original first lifted Pfaffian and Haar normalization. This is a body law on the actual generated first-shell histories, not the signed physical retained marginal or a law at deterministic \(V_1\).

Uniform accretivity, oriented Pfaffian positivity and the bounded Wilson norm yield \(e^{-CV}\le P_L(U)\le e^{CV}\), with \(V=N^4\) (the unchanged scalar first-kernel normalization is included, or cancels). Thus the pure Wilson pressure ratio between \(\beta/2\) and \(\beta\) gives
\[
 \mathbb E_{\rm body} E\le
 \frac2\beta\log \mathbb E_{\rm body} e^{\beta E/2}
 \le C V/\beta.
\]
The upper step bounds the ratio by \(e^{CV}\,Z_{\rm g}(\beta/2)/Z_{\rm g}(\beta)\); the physical pure ratio bound is the same one used in [the Wilson pressure comparison](../majorana_elimination/endpoint_pfaffian_pressure.md). Only block-translation symmetry is needed: for any plaquette in any of the finitely many residue classes of this blocking, the expectation of its defect is \(O(1/\beta)\), with a constant depending on that finite index.

Fix a ratio-nine cell and the finite fine hull used by the output predictors relevant to it. Under this body law, all those plaquettes have chord at most a fixed \(\delta>0\) except on a set of probability \(C_\delta/\beta\), by Markov and the finite union bound. In a lifted contractible hull, the ordered coordinate tree frames flatten all needed links up to \(O_R(\delta)\), by telescoping the corresponding finite surface words. This is a **common** fine/coarse frame (coarse centers inherit the fine tree trivializers). The clean-branch score argument in [the fallback-path comparison](NATIVE_FALLBACK_PATH_CONDITIONAL_COST.md) puts each exact predictor within \(O_R(\delta)\) of the same cell's fine three-link reference. No assumption of independent fine plaquettes is made.

Conditional on \(U\) and the actual tags, noise along each output edge is the stated \(SU(2)\) density proportional to \(\exp[-k\,\mathrm{chord}(V_{1,e},Q_e)^2/2]\). A Haar ball of radius \((1+k)^{-1/2}\) bounds its normalizer below by \(c(1+k)^{-3/2}\), so its tail at chord \(s>0\) is at most \(C(1+k)^{3/2}e^{-ks^2/2}\). Use a fixed \(s\) small compared with the requested common chart tolerance and then choose \(\delta\) sufficiently small. Consequently one prescribed second-block cell satisfies the actual relative alignment condition, or the stringent joint small-link chart, except with probability
\[
 O(\beta^{-1})+C(1+k)^{3/2}e^{-ck}
\]
for fixed geometry and tolerances. The expected fraction of bad cells obeys the same bound by block translations. This does not give an all-cells event in growing volume, an exponential bad-path bound, or control after the next signed Pfaffian reweighting. It justifies a genuine local supply for the [good-compression / exact bad Schur split](TWO_SHELL_GOOD_COMPRESSION_AND_BAD_SCHUR.md) on the positive first-shell body, and identifies where the physical signed proof needs more than a one-cell estimate.
