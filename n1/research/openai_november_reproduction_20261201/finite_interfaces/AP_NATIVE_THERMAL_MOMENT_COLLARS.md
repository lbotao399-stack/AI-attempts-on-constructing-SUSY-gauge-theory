# Native AP thermal-moment collars beyond uniform bounded marks

Keep the original AP transfer, Gauss projection, grading and native signed denominator; use the cyclic transfer split of [the bounded multiclock theorem](AP_NATIVE_MULTICLOCK_FILTER.md), with all transfer powers summing to the original vacuum power. Write \(S(t)=e^{-tH}\), \(\mathcal T=Na\), \(\rho=S(\mathcal T)/\operatorname{Tr}S(\mathcal T)\). Work first at each finite cutoff with actual bounded slice marks \(A_i=A_i^*\) (bounds may diverge with the cutoff), including deterministic field renormalizations. Compress to the transfer support at separated clocks. Put \(m_p(A)=(\operatorname{Tr}\rho |A|^p)^{1/p}\) on the actual physical subspace. If there is a transfer kernel, use the moments of the compressed marks in the separated theorem below, or bound the needed even integer moments separately for that compression; for the two-point theorem no such extra input is used.

## The nearest-clock Schatten split

For each strictly separated cyclic word with real gap \(b_i>0\) between marks \(i\) and \(i+1\), let \(d_i=\min(b_{i-1},b_i)\). Choose \(p_i\ge\mathcal T/d_i\); the sharp expression below allows real exponents, or use the next even integer at no relevant scale cost. Split the transfer before and after \(A_i\) by \(\mathcal T/(2p_i)\) each. The remaining real power on each link is nonnegative since its two allocations are each at most \(b_i/2\); allocate its own Schatten index \(\mathcal T\) divided by that remainder, with index \(\infty\) at zero. Hölder exponents sum to one. Pure imaginary transfer shifts are unitary on the support and cost no norm. On each marked factor use
\[
 \|\rho^{1/(2p)} A\rho^{1/(2p)}\|_p\le m_p(A).
\]
Indeed factor it using \(X=|A|^{1/2}\rho^{1/(2p)}\) as \(X^*\operatorname{sgn}(A)X\). Complex interpolation of \(|A|^{pz/2}\rho^{z/2}\) between operator norm on \(\Re z=0\) and Hilbert–Schmidt norm on \(\Re z=1\) gives \(\|X\|_{2p}\le(\operatorname{Tr}\rho |A|^p)^{1/(2p)}\), then apply Hölder. At a kernel use either support powers on the imaginary axis or positive regularization followed by a limit on spectral truncations. All normalization factors cancel against the **same** \(\operatorname{Tr}S(\mathcal T)\). Thus, for the original measurable ordered word, and also at complex shifts with the respective real gaps,
\[
 |F(\mathbf z)|\le\prod_i m_{p_i}(A_i).
\tag{1}
\]
This neither substitutes an unsigned path measure nor requires uniform \(\|A_i\|\). It does require the actual completed time split and actual moments.

## A quantitative collision criterion

On a sequence with \(0<\mathcal T_-\le\mathcal T\le\mathcal T_+<\infty\), suppose the actual moments are uniformly bounded by \(K_i p^{\alpha_i}\), \(\alpha_i\ge0\), at the spatial positions (or uniformly for the already spatially integrated marks) used in the test. Define \(\gamma=\max_{i\ne j}(\alpha_i+\alpha_j)<1\). For growing physical circumference the displayed estimate retains the factor \(\mathcal T^{\sum\alpha_i}\); making it uniform there needs a separate input. Equation (1) bounds each order chamber by a constant times \(\prod_i d_i^{-\alpha_i}\). Expand \(d_i^{-\alpha_i}\le b_{i-1}^{-\alpha_i}+b_i^{-\alpha_i}\). In each term, any one gap gets at most the sum of the exponents of its two incident marks, so all gap powers are at most \(\gamma<1\).

For compact cell-integrated spatial test factors as in [native smearing](AP_NATIVE_SPACETIME_SMEARING.md), the temporal collar \(0<\min b_i\le d\) therefore has absolute contribution \(O((d+a)^{1-\gamma})\). For clarity, fix the cyclic order and a maximal gap (which is at least \(\mathcal T_-/k\)), and omit its factor at constant cost. Fix an origin clock; the other \(k-1\) non-maximal gaps are positive integer multiples of \(a\) with total at most \(\mathcal T_+\). Drop that constraint for the positive upper bound. The weighted independent sums satisfy
\[
 a\sum_{1\le n\le r/a}(na)^{-\xi}\le \frac{r^{1-\xi}}{1-\xi}\qquad(0\le\xi<1).
\]
If there is a small gap, take the union over the non-maximal choices and use this inequality with \(r=d+a\) on one factor. There are only finitely many orders and gap choices. The same estimates hold with reflected supports inside a fixed chart, carrying the original grade signs under an absolute value. Coincident-clock entries may be omitted in constructing the ordinary separated-data smearing. To identify this with an exact Gram including actual completions, either take test configurations excluding collisions by construction or verify their vanishing smeared contribution separately (for example, a uniform bound \(O(a^{-\gamma'})\), \(\gamma'<1\), on all such completed entries is sufficient). There is no inferred positivity of an arbitrary removed diagonal.

For Gaussian energy filters at width \(\epsilon\), the same argument as for bounded marks uses a complex disc of radius \(D/4\), \(D=\min b_i\), in one clock coordinate: all real gaps on it remain within a fixed factor of the original ones, so (1) and Cauchy give a difference envelope \(C\prod d_i^{-\alpha_i}\min(1,\epsilon^2/D^2)\). Centering the filter removes the first derivative as before. Decompose the separated grid into \(D\le\epsilon+a\) and dyadic annuli above it; the collar estimate makes the total loss \(O((\epsilon+a)^{1-\gamma})\). Thus dense tested separated limits extend by the quantified collar after removing boundedly many Gaussian regulators, and native graded Gram positivity passes if actual completions are controlled as above. This uses the true thermal moments on one cutoff/volume history, not the divergent operator bounds. It neither proves the moments at a tuned mass nor treats a borderline \(\gamma=1\).

## Direct native CAR tests and a strict-strip no-go with divergent normalization

For Hermitian native gauge-dressed CAR marks \(O\) of [the actual contact formula](AP_NATIVE_ODD_CONTACT_DISSIPATION.md),
\[
 O^2=\mathcal C(U) I,\qquad
 \mathcal C(U)=f^\dagger((1+m)I+W_{\rm sp})^{-1}f .
\]
Thus on the physical space the full native thermal moment \(\operatorname{Tr}\rho |rO|^p\) is exactly the true positive AP slice gauge expectation of \(|r|^p\mathcal C(U)^{p/2}\), with the original signed vacuum. The test is consequently in scalar slice moments for these full marks. If the positive transfer is injective there is no compression qualification. For example uniform actual bounds \(\operatorname{Tr}\rho\mathcal C^{p/2}\le K^p p^{\alpha p}|r|^{-p}\) with common \(\alpha<1/2\) suffice for all finite such words. No concentration estimate of this strength is asserted here.

There is an unconditional two-point refinement on any fixed strict subpole strip. For original zero-heat dressed clover packets (and the uniform small heat family in the [contact proof](AP_NATIVE_ODD_CONTACT_DISSIPATION.md)), let \(\widetilde O=O/C_O(0)^{1/2}\) use the **exact** native contact. This normalization can diverge. The contact floor and the long-clock strict-strip estimate give \(C_{\widetilde O}(t)\le\exp[-cN/\beta]\) for \(t=\lfloor N/3\rfloor\), after absorbing the uniform polynomial cost; \(C_{\widetilde O}(0)=1\). For \(0<j\le t\) log convexity yields \(C_{\widetilde O}(j)\le C_{\widetilde O}(t)^{j/t}\le e^{-c'j/\beta}\); beyond \(t\) up to \(N/2\) monotonicity gives the same envelope after shrinking \(c'\). Monotonicity and convexity use the full nonnegative AP absolute-gap kernel and include any zero-transfer mass at contact. The second half follows by reflection of the clocks. For two possibly different Hermitian normalized packets, the same bound for absolute mixed reads follows by Schwarz in the positive Hilbert–Schmidt inner product with both thermal arcs, even with kernel at the completed contact. Uniformly at fixed physical circumference,
\[
 a\sum_{j=0}^{N-1}|C_{\widetilde O,\widetilde O'}(j)|\le C a\beta .
\]
This gives vanishing ordinary spacetime-tested odd two-point data with this genuine contact normalization, and still vanishing after a common **correlator** enhancement \(o((a\beta)^{-1})\). At scale \(1/(a\beta)\) the bounds give only a bounded total variation family in relative time with every limit supported at equal times, not a nonzero coefficient. In particular it cannot supply a reflected separated odd state. The result is uniform for the original packets with a uniform donor contact floor and separated-cofactor estimate, and does not infer an unproved upper energy cost or a candidate mass. Divergent higher-point field renormalizations and the tuned trajectory still need measured moments or a different supplier.

[Exact finite split and scalar clock replay](check_ap_native_thermal_moment_collars.mjs).
