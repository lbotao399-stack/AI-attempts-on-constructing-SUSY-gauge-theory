# Two moving gaps in the finite chronological trace

Let $X$ be a finite positive semidefinite matrix, $b(s)$ an ordered list of $n$ matrices, and $Y(s)$ positive integer gaps. The source assumes positive integers $p,\mathrm{width}$ and

$$
N=2p\,\mathrm{width}=n\,\mathrm{width}
  +\sum_{\substack{0\le s<n\\\mathrm{trace\ gaps}}}Y(s),
\qquad Q(X,N)=|\operatorname{Tr}X^N|>0.
$$

At distinct positions $i,j$ put $Z(i)=Y(i)+m$, $Z(j)=Y(j)-m$ for an integer $m\ge0$. Keep every other gap fixed. If $m<R\le\min(Y(i),Y(j))$, then

$$
\left|\operatorname{Tr}\prod_{s=0}^{n-1} b(s)X^{Z(s)}
-\operatorname{Tr}\prod_{s=0}^{n-1} b(s)X^{Y(s)}\right|
\le \frac{2m}{R}\,\mathrm{cost}(X,b,p,N),
$$

where the products run in increasing order and the submitted cost is

$$
\mathrm{cost}(X,b,p,N)=Q(X,N)^{1-n/(2p)}
\prod_{s=0}^{n-1}\left|\operatorname{Tr}\!\left[(b(s)^*b(s))^p\right]\right|^{1/(2p)}.
$$

For complex $z$ use the source's `leap`, which acts on a positive eigenvalue $\lambda$ by $\exp(z\log\lambda)$ and vanishes on the kernel. In the trace $F(z)$ use the exponents $Y(i)+z$, $Y(j)-z$ and the unchanged powers at the remaining positions. Then $F$ is entire. On $|z|<R$ the real exponents are nonnegative and their sum is fixed. The submitted matrix Hölder estimate `estimation` gives $|F(z)|\le\mathrm{cost}(X,b,p,N)$. Applying the disk Schwarz lemma to $F(z)-F(0)$ gives

$$
|F(m)-F(0)|\le(2m/R)\,\mathrm{cost}(X,b,p,N).
$$

All endpoint exponents are positive, so the source's holomorphic powers equal the ordinary matrix powers at $0$ and $m$. Taking $R=2r$ under the submitted bounds $m\le r$ and $2r<Y(s)$ recovers `YM.Holder.finite_lip` with its original cost. The two-gap inequality only requires positivity at the spectator gaps. [Lean proof](OctoberChronologicalTrace.lean) · [Fresh-kernel replay](chronological_trace_replay.json)

In the submitted construction `TimeKernel.passage` uses this estimate for the finite-rank kernels. `Slice.Time.powering`, `Slice.Time.organized` and `Extraction.Difference.primitive` use it for directional differences of lattice correlation functions. Equicontinuity and raw limit extraction supply `MergeProof.Accent.rated` on the public existence path. A direct read of the project objects verified all 19 edges from `YangMills.jointExistence` to `YM.Holder.finite_lip`. [Checked edges](chronological_dependency_path.json)
