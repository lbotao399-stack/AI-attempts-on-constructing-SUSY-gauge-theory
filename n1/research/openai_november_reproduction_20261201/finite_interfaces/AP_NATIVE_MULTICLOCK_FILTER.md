# Native separated AP words: volume-uniform clock regularity and energy filtering

Keep the original physical transfer \(T\), exact AP signed vacuum \(\operatorname{Tr}_{\rm phys} T^N\), Gauss projection and the prescribed coherent order of the complete source marks. Use on the common physical subspace bounded representatives \(A_1,\dots,A_k\) for these marks, with bounds \(M_i\) uniform over the chosen cutoffs and volumes. The marked blocks may themselves have fixed temporal width; in the formula below put that block into its completed operator representative and measure the intervening gap between its edges. The transfer powers in the cyclic word must sum to the original unmarked trace power; if the marks consume transfer powers which the physical vacuum includes, retain the resulting ratio of these two vacuum powers **separately**. In particular the bound below needs no such ratio for slice insertions, for cuts whose factorized representation already sums to the vacuum power, or for representatives that explicitly retain their slab transfer factors in the Hölder split. This bookkeeping is essential, not an automatic assertion about arbitrary finite-width observables.

Let \(H=-a^{-1}\log(T/\|T\|)\) on the transfer support, \(\mathcal T=Na\), and write \(S(s)=e^{-sH}\). Take a strictly separated cyclic word of slice insertions at positive actual physical gaps \(b_i\), with \(\sum b_i=\mathcal T\),
\[
 F({\bf z})=\frac{\operatorname{Tr}_{\rm phys}
 [A_1S(b_1+z_2-z_1) A_2S(b_2+z_3-z_2)\cdots A_kS(b_k+z_1-z_k)]}
 {\operatorname{Tr}_{\rm phys}S(\mathcal T)} .
\]
For real shifts corresponding to actual integer placements this is the ordered original AP word, including its fixed grading/order convention. Noninteger clocks and complex shifts are auxiliary transfer interpolants; no boundary condition or normalization is changed. If the transfer has a kernel, positive gaps remove it on both adjacent sides of every insertion, so use \(P A_i P\) on its support, with \(P=1_{(0,\infty)}(T)\), without changing \(F\).

## Joint volume-uniform clock estimate

Throughout the tube where each \(s_i=\operatorname{Re}(b_i+z_{i+1}-z_i)>0\), the AP word satisfies
\[
 |F({\bf z})|\le \prod_i M_i .
\]
Indeed use operator norms for the \(A_i\) and the Schatten index \(p_i=\mathcal T/s_i\) for its adjacent complex transfer power. Its norm is exactly \((\operatorname{Tr}_{\rm phys}S(\mathcal T))^{s_i/\mathcal T}\) by the positive spectral calculus, and \(\sum p_i^{-1}=1\). Imaginary shifts commute with the corresponding real power and cost nothing. Holomorphy in the open tube follows first for spectral projections and then by local trace-norm convergence. To see the latter even if only \(S(\mathcal T)\) is assumed trace class, assign the Schatten indices separately at each evaluation point: a replacement of a power by its discarded spectral tail costs exactly the corresponding fractional power of \(\operatorname{Tr}[1_{H>L}S(\mathcal T)]/\operatorname{Tr}S(\mathcal T)\). On each compact subset of the tube all fractional powers have a positive minimum at fixed cutoff, so truncations converge there uniformly. No bound uniform in cutoff for the partition itself is needed.

If all real gaps are at least \(d>0\), a one-coordinate disc of radius \(d/2\) remains in the tube around *every* imaginary displacement. Cauchy therefore gives
\[
 |\partial_{z_i}F|\le 2M/d,\qquad
 |\partial_{z_i}^2F|\le8M/d^2,\qquad M=\prod_i M_i .
\]
Coordinate perturbations that leave the real gap floor \(d\) consequently cost at most \((2M/d)\) times their total size. The same estimates apply to arbitrary mixtures by linearity for each word. In a reflected Gram with distinct originally ordered insertions and every unmarked gap at least \(d\), each entry is a word of this kind after carrying all coherent adjoints and fixed grading signs through the trace. This proves cutoff- and volume-uniform equicontinuity on ordered, strictly separated configurations. In particular uniform convergence on compact configurations follows from common pointwise limits on a dense set of times (on the actual lattice-rounded placements) and these moduli, provided the hypotheses hold over that compact family. This replaces separate clock equicontinuity hypotheses for each such bounded word. It does not provide the pointwise limits or say anything about overlapping insertions.

## Energy-regular representatives at strictly separated clocks

Use the original real-time evolution on the support and define \(A_{i,\epsilon}=\int g_\epsilon(t)e^{itH} A_i e^{-itH}\,dt\) with centered Gaussian of variance \(\epsilon^2\). It preserves gauge singlet and grading. It has \(\|A_{i,\epsilon}\|\le M_i\) and
\(\|[H,A_{i,\epsilon}]\|\le \sqrt{2/\pi}\,M_i/\epsilon\) in physical units, by differentiating the translated integrable kernel. Thus for fixed \(\epsilon\) these marks have the energy-multiplier bound in [the existing product test](AP_NATIVE_ENERGY_REGULAR_PRODUCTS.md), even on increasing physical circumference.

Insertion of the filtered representatives replaces \(F(0)\) by the Gaussian average of \(F(i{\bf t})\) (with the equivalent all-minus convention if real-time evolution is written oppositely). At fixed other imaginary clocks, Taylor's formula along the imaginary axis and centering remove the first derivative exactly. The uniform second derivative above then gives
\[
 \left|F_{\boldsymbol\epsilon}-F(0)\right|\;\le\;
 4 M\sum_{i=1}^k \epsilon_i^2/d^2.
\]
Integrate sequentially and telescope; no analyticity assumption on the mark itself is used. In particular one may first fix a small physical filter scale, apply the bounded-commutator theorem to mixed reflected words, and send the filter scale to zero *after* obtaining limits at separated clocks. The error transfer is quantitative in the native vacuum units and independent of spatial volume, AP circumference or \(\|[H,A_i]\|\) for the original marks. No claim is made that real-time filtered marks are local Euclidean insertions: the point is that their gap regularity costs no change of the limiting strictly separated native data at fixed gap. If norms grow with field renormalization, a shrinking collar is used, finite-width words lose vacuum powers, or the native cutoff gap tends to zero, the stated bounds retain their actual \(M,d\) and vacuum costs. In particular they do not identify the literal cut contact, overcome the strict-strip example, or close X4 on the tuned trajectory.

[Exact finite transfer identities and separated-clock error replay](check_ap_native_multiclock_filter.mjs).