# Independent review of the normalized chiral vacuum fraction

I checked the [fine-to-Schur comparison](chiral_vacuum_fraction.md), Git blob `8381f508bda920c5a56100dd2dbf66e3cd2decdf`, SHA-256 `10b6c46cbd71e1dc306c351ab72ec94365bf6e272a9753270c462ca0ecb4684c`, at input main `44e3d4238f76eaecacc2a88a260656ce64898617`.

The [chiral Schur identity](local_retained_schur.md) gives a normal contraction $S$ with $S+S^*=2S^*S$. The same identity holds for the fine half overlap $D$. For either $K=D,S$ the squared physical massive matrix obeys
$$
 [s+(1-s)K]^*[s+(1-s)K]=s^2+(1-s^2)K^*K .
$$
The intrinsic charge normalization fixes the positive massive Pfaffian. With $x=N^{-2}$ and $u$ any positive eigenvalue of $K^*K$, one singular coordinate therefore contributes $f(v)^{-1/4}$ to its massless fraction $R_K$, where $v=x(1-u)/u$ and $f(v)=(1+v)^3(1+3v)/(1+2v)^3$. At $u=1$ this factor is one. At $u=0$ the compensated denominator is positive and the numerator vanishes. The kernel isomorphism $P:\ker D\to\ker S$ in the same source settles both vacuum-zero cases.

On an invertible field $S^{-1}$ is the orthogonal compression of $D^{-1}$ to the retained space. Compression decreases every decreasingly ordered singular value of the inverse by the singular min–max principle. Reciprocation consequently gives $u_i(D)\le u_i(S)$ for each retained index $i$ in increasing order. Write $\ell(u)=\log f(x(1-u)/u)$. Direct differentiation gives
$$
 (\log f)'(v)=\frac{6v^2}{(1+v)(1+2v)(1+3v)}.
$$
In particular $\ell$ is decreasing and nonnegative. Omitting the fine coordinates above the retained rank then proves $R_D\le R_S$, including for an empty retained space.

For $v>0$, bounding the denominator of this integrand above by its endpoint value and below by one gives
$$
 \frac{v}{3}(\log f)'(v)\le \log f(v)\le 2v^3 .
$$
Thus $0\le -d\log\ell(u)/d\log u\le 3/(1-u)$, at most six for $0<u\le1/2$. Put $t=1/\beta$, the fine low-band threshold. The [ordered low singular-value comparison](block_local_soft_space_review.md) ensures that every index with $u_i(D)\le t^2$ has a paired retained index and
$$
 \frac{u_i(S)}{u_i(D)}\le(1-2\eta)^{-2},
 \qquad \eta\le C\beta^{-3/2}.
$$
The upper endpoints of these intervals are below $1/2$ for sufficiently large $N$. Integrating the preceding slope bound proves $\ell(u_i(S))\ge\gamma\ell(u_i(D))$ there, with $\gamma=(1-2\eta)^{12}$. On the remaining fine band every summand of $-\log R_D$ is at most $x^3/(2t^6)$. Its total is at most $12N^4 x^3/(2t^6)=6\beta^6/N^2=H_{\rm tail}$. Dropping the nonnegative hard contribution to $-\log R_S$ gives
$$
 R_D\le R_S\le e^{\gamma H_{\rm tail}}R_D^\gamma .
$$

For $0<\gamma<1$, maximizing $y^\gamma-y$ on the closed unit interval gives $(1-\gamma)\gamma^{\gamma/(1-\gamma)}\le1-\gamma\le24\eta$. Hence the pointwise additive error is at most $e^{\gamma H_{\rm tail}}-1+24\eta$, uniformly in the multiplicity of arbitrarily small positive singular values. The case $\gamma=1$ follows directly. Under the probability with the original compensated density $G_3$, Jensen's inequality gives
$$
 \frac{Z_0}{J(m)}\le \mathbb E_m R_S
 \le e^{\gamma H_{\rm tail}}\left(\frac{Z_0}{J(m)}\right)^\gamma .
$$
Replacing that density by its [positive finite-range approximation](finite_range_compensated_endpoint.md) multiplies its normalized Radon–Nikodym derivative by a factor in $[e^{-2N^{-p}},e^{2N^{-p}}]$. This changes either mean by at most $e^{2N^{-p}}-1$. The equivalence of the two cutoff-uniform positivity tests follows. A positive lower bound for the retained expectation still requires information about the gauge law. The estimate controls additive errors even for vanishing fractions; its relative error bound can diverge there.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
