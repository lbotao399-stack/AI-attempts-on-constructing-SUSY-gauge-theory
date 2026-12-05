# A four-dimensional low-mode count for the thermal adjoint overlap

Issue #305, C14, input main `f52d7c3aa1e4650dce70bf80a358411a796ae953`. Li Botao (operator), OpenAI Codex (derivation). Let $D$ be the original half-normalized massless overlap on the thermal torus of side $N$, with $V=N^4$ sites and $12V$ spin-colour-site coordinates. For $t\ge0$ count the singular values at most $t$, with their full multiplicities, by $\operatorname{rank}\mathbf1_{[0,t^2]}(D^*D)$. On each field in the support of the original weight,
$$
 \operatorname{rank}\mathbf1_{[0,t^2]}(D^*D)
 \le 3072\sum_{\substack{x\\\mathrm{sites}}}
            (14t^2+N^{-2}+W(x))^2.                                      \tag{1}
$$
Here $W(x)$ is thirty times the largest adjoint plaquette chord $\|1-\operatorname{Ad}U_p\|$ among faces with a vertex within graph distance four of $x$. It takes values in $[0,1/2]$ by the [support bound](gauge_weight.md). It measures local curvature on the actual field.

### Local form of the November Wilson estimate

Use the shifts $T_i$, including the thermal seam, the four Hermitian spin matrices $\gamma_i$, and the operators $\mathrm{lap}_i=1-(T_i+T_i^*)/2$, $\mathrm{diff}_i=(T_i-T_i^*)/2$, $\mathrm{inc}_i=\mathrm{lap}_i+\gamma_i\mathrm{diff}_i$ of the [November chiral Wilson frame, lines 37–48](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L48). Its Wilson operator is $H_0=-1+\sum_{\substack{i=1,\ldots,4\\\mathrm{directions}}}\mathrm{inc}_i$. Write $L$ for the sum of the four $\mathrm{lap}_i$. Then $L=1+\operatorname{Re}H_0$. We localize the six pair errors in the [original gap proof, lines 128–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L215):
$$
 H_0^*H_0\ge1-W,\qquad H_0H_0^*\ge1-W,                              \tag{2}
$$
with $W$ acting by scalar multiplication on each site.

Indeed the diagonal-direction terms cancel by $\mathrm{inc}_i^*\mathrm{inc}_i=\mathrm{inc}_i+\mathrm{inc}_i^*$. For each of the six unordered pairs $i<j$ subtract the positive operator $(1-T_i)^*\mathrm{lap}_j(1-T_i)$ from $\mathrm{inc}_i^*\mathrm{inc}_j+\mathrm{inc}_j^*\mathrm{inc}_i$. The remainder is the sum of
$$
\begin{aligned}
 &\tfrac12(1-T_i)^*[1-T_i,\mathrm{lap}_j]+\text{its adjoint},\\
 &\gamma_j[\mathrm{lap}_i,\mathrm{diff}_j]
  +\gamma_i[\mathrm{lap}_j,\mathrm{diff}_i]
  -\gamma_i\gamma_j[\mathrm{diff}_i,\mathrm{diff}_j].
\end{aligned}
$$
Expand each commutator into differences of two oriented shift paths. The first line has total absolute coefficient at most two (including its adjoint). Each of the other three commutators has total at most one, since each shift average or difference has coefficient sum one after the constant commutes out. Each resulting path difference has one elementary plaquette and at most one additional shift. Its two paths start at $x$ and end at the same $y$. Its spin-colour block has norm at most that face chord, since the parallel transports, spin factors and possible seam signs have norm one and the spin seam is flat. Both endpoints are within three steps of a vertex of the face. For any field vector $u$, a term of absolute coefficient $c$ therefore costs at most $c\sum_x \|1-\operatorname{Ad}U_p\|(\|u(x)\|^2+\|u(y)\|^2)/2$ in its quadratic form, with the sum over starting sites and the face translated with the path. For each path type $x\mapsto y$ is a translation. The cost per pair is consequently at most five times the quadratic form of multiplication by $W/30$. Summing the six pairs proves the first inequality in (2). The identity $H_0^*=\mathrm{chir}\,H_0\,\mathrm{chir}$ and commutation of $W$ with spin chirality give the second.

Let $S=(H_0^*H_0)^{1/2}$, $X=(H_0H_0^*)^{1/2}$ and $H_0=V_{\rm pol} S$ be the polar decomposition. Operator monotonicity of the square root in (2) gives both $S,X\ge(1-W)^{1/2}\ge1-W$. Each directional hopping pair acts on complementary spin projections with unitary shifts, so $\|S\|\le3+4=7$ as in [the hard band proof](massive_vacuum_bulk.md). The donor normalization $2D=1+V_{\rm pol}$ now gives the exact identity and form bound
$$
 4DSD^*=S+X+H_0+H_0^*,\qquad
 L=2DSD^*+1-(S+X)/2\le14D^*D+W.                                      \tag{3}
$$
We used normality of $D$. Every vector in the spectral subspace on the left of (1) thus satisfies $\langle u,(L-W)u\rangle\le14t^2\|u\|^2$.

### Counting the comparison eigenvalues

The positive operator $A=L+N^{-2}$ has the diagonal heat estimate
$$
 \operatorname{tr}_{\rm spin,color}e^{-vA}(x,x)\le192v^{-2}\quad(v>0).
$$
To see this, expand $e^{-vL}$ as $e^{-4v}$ times the exponential of $v\sum_i(T_i+T_i^*)/2$ over the four directions. Each path from $x$ back to $x$ contributes a unitary with trace of modulus at most twelve. The sum of the positive scalar path weights is the periodic free heat kernel. In one dimension its diagonal is bounded by $N^{-1}+\sqrt{\pi/(8v)}$: choose momentum labels $|k|\le N/2$, use $1-\cos(2\pi k/N)\ge8k^2/N^2$ and bound the positive decreasing Gaussian sum by its integral plus the zero term. Take the fourth power and multiply by $12e^{-v/N^2}$. With $z=\sqrt v/N$, $(1+z)^4e^{-z^2}\le16$ follows separately on $z\le1$ and $z\ge1$ using $z^4 e^{-z^2}\le4/e^2$. This includes all windings.

Set $B(x)=W(x)+14t^2+N^{-2}>0$. By (3) and the min–max principle, the count in (1) is bounded by the number of nonpositive eigenvalues of $A-B$, hence by the number of eigenvalues at least one of $B^{1/2}A^{-1} B^{1/2}$. The latter follows by congruence with $A^{-1/2}$ and equality of the singular spectra of $A^{-1/2}B^{1/2}$ and its adjoint. Realize this positive matrix as $K^*K$, where $(Kf)(v)=e^{-vA/2}B^{1/2}f$ in the Hilbert space with measure $dv$ on $(0,\infty)$. Split its input pointwise into $vB(x)\le1/4$ and $vB(x)>1/4$. Heat contraction bounds the squared norm of the first operator by $1/4$, since $\int_0^{1/(4B(x))}B(x)\,dv=1/4$. The squared Hilbert–Schmidt norm of the second is at most
$$
 \sum_{\substack{x\\\mathrm{sites}}}
 B(x)\int_{1/(4B(x))}^\infty 192v^{-2}\,dv
 =768\sum_{\substack{x\\\mathrm{sites}}}B(x)^2 .
$$
Every unit vector in the singular subspace of $K$ with singular values at least one has image norm at least $1/2$ under the second operator by the triangle inequality. Sum its squared image norms over an orthonormal basis of this subspace. This proves (1), including equality at the counting threshold.

### Physical threshold on the original action shell

Each face can enter the maximum for at most $4\cdot9^4$ sites, by enclosing the radius-four ball about each of its four vertices in a side-nine cube. For a fundamental eigenangle $\theta_p$ the adjoint chord squared is $4\sin^2\theta_p\le8(1-\cos\theta_p)$. Thus
$$
 \sum_{\substack{x\\\mathrm{sites}}}W(x)^2
 \le 900\cdot4\cdot9^4\cdot8\,S_W/4,
$$
where $S_W/4$ is the sum of the original fundamental deficits. From (1), on the [retained range](massless_source_action_range.md) with upper endpoint $U$, for every $M\ge0$,
$$
 \frac{\operatorname{rank}\mathbf1_{[0,M^2/N^2]}(D^*D)}{12V}
 \le512\left[\frac{(14M^2+1)^2}{N^4}
          +\frac{900\cdot4\cdot9^4\cdot8\,U}{\beta_N}\right].          \tag{4}
$$
Under the normalized original massless vacuum law, the expectation of this fraction is bounded by (4) plus $2e^{-2V}$ by the source-tail proof. For the separately normalized full top-word law the same conclusion holds with an additional tail of at most $2^{1+r/2} e^{-2V}$ at fixed terminal rank $r$: its field density is at most one and its integral is at least $2^{-r/2} Z_0$. The vacuum high/low tail argument bounds the integral of the bare gauge weight on the discarded set by $2e^{-2V} Z_0$. These counts include all exact zeros. The number allowed by (4) can grow as $V/\beta_N$; it gives neither the inverse moment for a fixed row nor the normalized top-word mass of an open index sector.
