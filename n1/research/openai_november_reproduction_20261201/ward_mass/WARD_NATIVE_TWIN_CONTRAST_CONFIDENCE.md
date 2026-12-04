# Native four-read simultaneous confidence from actual contrast variances

Use the original undivided raw vector \(F=(p,A_+,U_+,A_-,U_-)\) for the N36 heavy four-clover problem; the vacuum component \(p\) is oriented, not \(|\operatorname{Pf}|\). This supplies a confidence-region constructor for the [four-read raw acceptance test](WARD_FOUR_RAW_CONTRAST_COMPILER.md). It uses independent native weighted path draws or independent exact pure Wilson draws, not an assumption of equilibrium for an existing archive. The entire physical Ward scale remains in the vector, including both AP arcs and complete spatial source contractions.

## Actual sampling input

For example use each complete independent [native annealing path](WARD_NATIVE_ANNEALED_OVERLAP.md), with the fully specified physical target on completion and exact invariant updates; equilibrium at each step is not required for unbiasedness. If using unknown partition ratios, let \(W'\) be the product of unnormalized incremental weights times any deterministic positive scale fixed by a pilot. Then \(E[W' F]=\nu E_{\mu_1}F\) with the **same deterministic positive** \(\nu\) for all five marks. No estimate divides by \(\nu\) or by a field's Pfaffian. Entire path draws are independent after the pilot; repeated states of one trajectory are not separate draws. One can also incorporate exact conditional paired projection of \(W'F\) in an actually sampled proposal law. In that case it is the expectation of weight times the entire raw vector, not a proposed weight multiplied by an unrelated conditional cofactor. A projection must be verified for its actual law and cannot be transferred from an iid forest to a nontrivial annealed path without replaying that conditional law.

Choose any invertible real \(5\times5\) matrix \(H\) from an independent pilot and then freeze it. One simple option is the vacuum plus four residual coordinates \(F_i-\alpha_i p\): use empirical pilot ratios or linear regression constants \(\alpha_i\), and do not reuse pilot uncertainty in the accepted proof. Or use a validated, nonsingular approximation to a pilot covariance whitening basis, with an arbitrary ridge. Take data in coordinates \(Y=H(W'F)\) (or the chosen unbiased projected vector). For each scalar direction \(i\) have an **outward pointwise range width** \(D_i\) for \(Y_i\) and an arithmetic envelope \(\epsilon_i\) for computing this actual combined expression. It is preferable to certify an envelope of the contrast itself; otherwise one may use a conservative componentwise envelope. A clip-and-replace rule is not intrinsically unbiased and is not used here. If bounds on random weights are large, the range terms below stay large. This is a real sample-limited obstruction.

## A certified paired variance upper bound

On a validation batch take \(m\) disjoint independent twins \((Y,Y')\) and put \(X_i=(Y_i-Y_i')^2/2\) for each twin. Then \(0\le X_i\le L_i=D_i^2/2\) and \(E X_i=\operatorname{Var}Y_i\) exactly, even for the signed raw cofactor. In particular use two independently drawn fields/paths, not two marks of the *same* field with unrelated Philox seeds. It is fine that each twin shares its field across the five marks. The sample average upper enclosure \(\overline x_i^\uparrow\) is accessible by using
\[
 X_i\le \min\{L_i,(|\widetilde Y_i-\widetilde Y_i'|+2\epsilon_i)^2/2\}.
\]
Every \(\mu_i=\operatorname{Var}Y_i\) then satisfies the upper bound
\[
 U_i=\min\left\{\frac{D_i^2}{4},
 \left(\sqrt{\overline x_i^\uparrow+\frac{L_i b}{2m}}
          +\sqrt{\frac{L_i b}{2m}}\right)^2\right\}
\]
except with probability at most \(e^{-b}\). The first cap is the deterministic bounded-range variance inequality. To prove the second, let \(X\in[0,L]\) have mean \(\mu\). For \(t\ge0\), \(E e^{-t X}\le \exp(-t\mu+t^2 L\mu/2)\) by the scalar quadratic upper bound on \(e^{-x}\) and \(X^2\le LX\). Exponential Markov with independent samples gives \(\bar X\ge\mu-\sqrt{2L\mu b/m}\) except with probability \(e^{-b}\) (the zero mean case is exact). Solve this scalar quadratic inequality for \(\sqrt\mu\). No asymptotic Gaussian error bar, Kurtosis assumption, or dimension-growing matrix norm bound is needed.

## Simultaneous mean region in original oriented units

On a separate batch of \(n\) chosen independent paths, calculate the five computed means \(\bar y_i\). With the same \(b\), Bernstein and the variance certificate enclose
\[
 \big| (H m_\star)_i-\bar y_i\big|
 \le r_i:=\epsilon_i+\sqrt{2U_i b/n}+\frac{2D_i b}{3n},
 \qquad m_\star=E(W'F).
\]
Indeed the centered scalar has absolute bound \(D_i\); the displayed radius is at least the exact inversion of \(n s^2/[2(\mu_i+D_i s/3)]\ge b\). The combined failure probability of all variance bounds and both mean tails is at most \(15e^{-b}\). The same argument works if the pilot chooses which correct sampler/path strategy or contrast basis to use and validation is independent conditional on this choice. For successive *preallocated* pilot/validation experiments, sum their failure budgets; do not silently choose the most favorable interval after many trials.

For any simultaneous raw direction \(c\), the exact lower support over the resulting oriented parallelepiped is
\[
 c^{\mathsf T} H^{-1}\bar y-\sum_{i=1}^5 r_i |(H^{-\mathsf T}c)_i|.
\]
Unlike taking separate marginal intervals on each raw current, this keeps the pilot's physically common fluctuation scale. Feed these supports directly into the four-read compiler, together with separate positive vacuum and dominant-input supports and all independent-history products in the original dictionary. It remains valid to choose tangent coefficients and directional ratios **after** this region exists: the region simultaneously covers the five original raw means, not a few fixed scalar directions. A statistical finite-cutoff acceptance is not a proof for all \(N\), and neither the actual mean nor this variance was evaluated in this note.

For an algebraic covariance stress test let a fair common scalar \(C=1\pm1/4\) multiply all five components, and add independent centered noises \(\epsilon E_i\) with \(E_i=\pm1\) to the four clovers only. At scale \(\epsilon=10^{-3}\), for a clover with physical mean coefficient \(1\) the variance is \(1/16+10^{-6}\); after subtracting the vacuum its variance is exactly \(10^{-6}\), a gain greater than \(62{,}500\), and this fact can be detected by the twin calculation. These are **synthetic** signed-vector moments, not an assertion about the ensemble. The range and interval radii remain honest even if the common-scale hypothesis fails on actual draws. Before purchasing more four-read sample count, compare measured validation variance of the true compiled directions and the raw Bernstein floor with the physical cancellation margins; report if the former improves but the latter remains unresolved.

[Exact twin, variance inversion, and simultaneous support replay](check_ward_native_twin_contrast_confidence.mjs).
