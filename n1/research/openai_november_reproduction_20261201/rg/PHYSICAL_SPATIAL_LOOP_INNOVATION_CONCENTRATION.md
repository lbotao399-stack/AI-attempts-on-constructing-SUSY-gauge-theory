# Concentration of actual spatial loop innovations over the full forward calendar

Keep the exact normalized native gauge transitions, original fine-history source weights and fresh predictable coarse links of [the preceding scale-local calculation](SCALE_LOCAL_FORWARD_INNOVATIONS.md). There is no downstream Pfaffian reweight at a stage where conditional independence is used. Let \(M_j=N/3^j\ge3\) denote the side at the stage's output and \(k_j\gtrsim\beta=4\log N\) its deterministic stiffness. Every \(p\) below is an elementary oriented plaquette with four distinct edges. Let \(\Delta_{j,p}\) be its deattenuated normalized scalar defect minus its conditional predictor defect.

For fixed depth, an actual predictor's plaquette trace \(t_p\) has the deterministic estimate
\[
 1-t_p^2,\ 1-t_p \ \le C \sum_{r\in{\cal H}(p)}(1-\tfrac12\operatorname{Re}\operatorname{tr}U_r),
\]
where \({\cal H}(p)\) is the complete bounded stencil at the **current** input scale. On a clean stencil it is the actual common-frame predictor estimate for both endpoints and the enclosing \(3\times3\) rectangle, followed by chord-squaring. If any stencil plaquette fails the fixed clean threshold, the largest bound \(2\) is already covered by increasing \(C\). The exact conditional output defect is \(1-a(k_j)^4+a(k_j)^4(1-t_p)\). Since \(1-a(k_j)=O(k_j^{-1})\), the largest mean plaquette defect \(e_j\) obeys \(e_j\le C_0 e_{j-1}+C_1/k_j\). The original fine normalization on the angular strip has \(e_0=O(\beta^{-1})\), from the [signed angular fine-law comparison][angular] and the physical single-plaquette exponential moment there; replacing absolute fine weight by \(H_a\) changes any bounded test by \(O(e^{-c\beta^2})\). Consequently \(\mathbb E(1-t_p^2)=O_d(\beta^{-1})\) and the integrated single-loop variance is \(O_d(\beta^{-2})\) at any fixed depth. This recurrence grows like \(C_0^d\) as a bound, and supplies no uniformly weak predictor drift for a full physical-scale calendar.

There is a full-calendar stochastic estimate that needs no bound on that drift. For each shell use a uniform scalar weight \(b_{j,p}=B_j/(6M_j^4)\) on its plaquettes with bounded, pre-noise measurable \(B_j\). The overlap degree of the plaquette family is bounded uniformly in volume. The earlier rough-predictor conditional variance bound gives
\[
 \sum_{j\le d}\mathbb E\Big[\Big|\sum_p b_{j,p}\Delta_{j,p}\Big|^2
                       \,\Big|\,{\cal F}_{j,{\rm pre}}\Big]
       \le \frac{C}{\beta}\sum_{j\le d} M_j^{-4}
       \le \frac{C'}{\beta M_d^4}.
\]
Orthogonality of actual martingale increments and the maximal \(L^2\) inequality give the same scale for maximal partial sums. This persists at \(d=O(\log N)\) with fixed terminal \(M_d\): the number of noisy shells does not multiply the final error by \(\log N\).

In fact these partial sums concentrate with tail \(2\exp[-c x^2\beta M_d^4]\) at deviation \(x>0\), up to fixed constants. For a single radial Wilson noise its chord \(R\) obeys \(\mathbb E e^{c k R^2}\le C\) by comparing radial normalizers at \(k\) and \((1-2c)k\). A loop trace difference from its noiseless value is bounded by \(C\sum R_e\); the deterministic deattenuation is bounded at fixed length. Centering leaves a conditional sub-Gaussian variable with moment generating function bounded by \(e^{C\lambda^2/k_j}\) for all real \(\lambda\): symmetrize by an independent copy and sum its even moments from the quadratic exponential bound. Color the bounded-degree loop-overlap graph; within each color the centered variables are independent conditionally, and Hölder across colors pays only a fixed factor in the proxy. Multiplying the conditional exponential supermartingales over actual stages and applying the maximal inequality gives the stated tail. The same proof works for averaged windows with a uniformly bounded overlap degree and comparable volume at each scale.

The weights \(H_a(U)\) that dominate all fixed weighted original fine-source comasses are measurable before any of these gauge draws. Normalized integration under this initial law preserves the exponential bound exactly; in original signed vacuum units the total factor is \(Z_{\rm clip}/Z_m=1+O(e^{-c\beta^2})\). This controls the **noise** component of a spatially averaged probe, not the accumulated actual predictor drift or the signed retained coefficient after dependence on subsequent noise.

[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
