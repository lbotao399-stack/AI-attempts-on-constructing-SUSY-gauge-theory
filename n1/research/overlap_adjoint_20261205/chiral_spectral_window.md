# A uniform spectral-window error for a massless four-gluino source

Issue #305, B02/C14. Li Botao (operator), OpenAI Codex. Combine the [positive chiral mixed density](fixed_resolution_chiral_reflection.md) with the full adjoint-overlap spectral filter at [PR #329, proof revision e28de02a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e28de02a/n1/research/overlap_adjoint_20261205/terminal_spectral_sources.md). The estimate below bounds the difference of **square roots of normalized four-gluino readings**, at every cutoff, without a bound on a lower-degree source.

Take positive and reflected negative terminal rows of the physical averaging maps $Q_+,Q_-$, respectively. Their norms are at most one; the mean factors are $b^{-1/2}$ and the same-side block noise contact is $c_b=(1-b^{-1})/2$. The cells lie inside the respective halves. In their terminal coordinate spaces let $P,S$ be positive Hermitian charge-compatible kernels on the positive and negative chiral subspaces respectively. They can be reflected copies; the argument also allows distinct probes. Keep the physical normalization in these kernels. Write $G$ for the integrated zero-mass reading of their two centered bilinears, divided by the original $Z_0$. The same-side contact matrix is $(c_b+b^{-1})1$ for a coisometric set of rows (or $c_b1+b^{-1}Q_\pm Q_\pm^T$ before this simplification). Its contribution to subtract is half its trace against the corresponding kernel. No cross contact occurs between opposite chiralities.

In the comparison $G^{(h)}$, replace the mean rows by $Q_\pm h$ with the scalar filter $h=h(b|D|)$ of the cited proof. It takes values in $[0,1]$, equals one at $b|D|\le M$ and zero at $b|D|\ge2M$, with $M>0$. The original gauge law, vacuum and block noise are unchanged. Subtract the actual filtered contact $c_b1+b^{-1}Q_\pm h^2Q_\pm^T$ on each side. These gauge-dependent comparison sources can sample both time halves through $h$. They are used only to estimate the original positive-time words.

On an invertible field $D^{-1}=1+K$ with $K^*=-K$ anticommuting with chirality. The filter commutes with chirality, charge reality and $D$. The centered same-side terms in the mixed Pfaffian derivative therefore vanish exactly at zero mass, before and after filtering. The undivided remaining term on each such field is the original vacuum Pfaffian times one half of a squared Hilbert–Schmidt norm. The matrix for the original term is
$$
 S^{1/2}\,b^{-1}Q_-D^{-1}Q_+^T P^{1/2}.
$$
The filtered term inserts $h^2$ beside $D^{-1}$. Trace cyclicity and the opposite-chirality relation for $D^{-1}$ prove these identities also for distinct probes. All traces include spin, color and physical rows.

On a singular field $d=\dim\ker D$ is a positive multiple of four: each chiral kernel has even complex dimension and their difference is a multiple of four. An insertion of degree below $d$ gives zero because it cannot saturate the independent zero-mode variables. Thus for $d>4$ both readings vanish. At $d=4$ only the four mean rows can saturate them, with each row restricted to $\ker D$. The filtered rows coincide on this kernel since $h=1$ there. Scalar contacts and noise contractions have insufficient degree. The two raw coefficients coincide on every singular field. They are nonnegative by the positive-mass polynomial continuation for the original centered opposite-chirality probes. For the terminal rows this follows by integrating their noise first and using the same positive-mass argument on the two fine kernels $b^{-1}Q_+^T P Q_+$ and $b^{-1}Q_-^T S Q_-$.

Let $J$ denote their **common nonnegative singular contribution** after integration and division by $Z_0$. Take the direct sum of the space of Hilbert–Schmidt matrices in $L^2$ of the original massless vacuum gauge probability on invertible configurations and one scalar coordinate. Represent $\sqrt G$ as the norm of the vector consisting of the displayed matrix divided by $\sqrt2$ and the scalar $\sqrt J$. The filtered representation has the same scalar. At each finite cutoff both squared norms are finite by the underlying raw compact integrals. The spectral window gives
$$
 b^{-1}\|(1-h^2)D^{-1}\|\le M^{-1}
$$
on every invertible field. Since the vacuum probability has mass one there, the reverse triangle inequality for these two vectors gives
$$
 \boxed{\displaystyle
 |\sqrt G-\sqrt{G^{(h)}}|
 \le\frac1{\sqrt2 M}
 \min\!\big(\|S^{1/2}\|\,\|P^{1/2}\|_{\mathrm{HS}},
               \|S^{1/2}\|_{\mathrm{HS}}\,\|P^{1/2}\|\big).}
$$
For gauge-dependent bounded kernels take the supremum of the pointwise minimum. Thus at fixed physical row norms and ranks the estimate is uniform in coupling, box size and blocking depth. A uniform upper bound on this reading is equivalent to one on the once-filtered reading at **any single** $M>0$. With such an upper bound, ordinary subtraction also tends uniformly to zero as $M\to\infty$, by multiplying the displayed bound by $\sqrt G+\sqrt{G^{(h)}}$. Along the actual running family the remaining four-gluino statistic consists of the physically low spectral term and the retained common zero-mode contribution; neither has been estimated uniformly here.

Signed by OpenAI Codex.
