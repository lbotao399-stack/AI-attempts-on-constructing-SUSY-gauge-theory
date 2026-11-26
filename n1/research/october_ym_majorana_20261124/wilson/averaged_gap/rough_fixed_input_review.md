# From the flat October cell to the fixed-input spectral count

Fix the ratio-three October patch order $J$, its branch hypotheses and outgoing stiffness $z\ge91/25$. Let $U$ denote the entire original fine connection and let $G_U=\mathbb E(Q_2^\dagger Q_2\mid U)$ integrate the original first outgoing gauge kernel. For $-1/2592\le m\le0$ the local joint form is
$$
\mathcal J_U(x,y)=W_U(x)+m\|x\|^2+
\|Q_1x-\sqrt3 y\|^2+\langle y,G_Uy\rangle .
$$
Here $W_U$ is the original fine Wilson half-gradient, $x$ is a fine spinor and $y$ an intermediate spinor. On the physical first Schur lift $x=\sqrt3 L_1^{-1}Q_1^\dagger y$, the first joint row vanishes. Thus the displayed form equals $\langle y,\mathbb E(\operatorname{Re}L_2\mid U)y\rangle$. The lift is independent of the sampled second-block connections. [Original joint matrix][joint]

### The flat bound before elimination

On flat input each positive first Schur floor in the [sharper Bloch certificate][sharp] came from minimizing $a\|x\|^2+\|Q_1x-\sqrt3 y\|^2$ over the first aliases. It therefore holds for every $x$. The unconditional central floor also holds before elimination. In fact the site variance $\|x\|^2-\|Q_1x\|^2\le54W_U(x)$, valid on every fine field and on unions of complete first cells, gives
$$
\begin{aligned}
\mathcal J_U(x,y)-\frac{3m}{1+m}\|y\|^2
&= W_U(x)+m(\|x\|^2-\|Q_1x\|^2)
+(1+m)\|Q_1x-\sqrt3 y/(1+m)\|^2+\langle y,G_Uy\rangle\ge0 ,
\end{aligned}
$$
since $1+54m\ge47/48$. The remaining high-alias elimination in the flat proof acts on $y$ alone. Hence the flat bound $\mathcal J_{\rm flat}(x,y)\ge\|y\|^2/64$ holds for every pair. The minimizer in the Hermitian fine form uses $(\operatorname{Re}L_1)^{-1}$; only the exact Schur test uses $L_1^{-1}$. The same variance gives $\operatorname{Re}L_1\ge hI$ with $h=47/2592$ for arbitrary $U$.

### Local comparison and sine windows

Use windows of $L=32768$ successive final nine-cells in each direction. On the covering lattice the window and the frame patches, connectors and internal links needed by its second-cell Grams fit in a fine coordinate cube of side at most $D=9L+2R+20$, where $R=3(J+3)$. If each plaquette chord there is at most $\epsilon$, one common ordered-path gauge makes every internal fundamental link differ from identity by at most $\delta=3D\epsilon$. Inserting one step into an ordered coordinate path costs at most $3D$ plaquette swaps. The thermal sign can be trivialized separately on this cube.

With $n=(2R+1)^4$, the constant frame has score at most $(8R\delta)^2/2$. The terms from a fixed point to the center in the minimizing score bound its center-normalized frame value by $(8n+4)R\delta$ in chord. The centered axial branch obeys the same bound by path length. Every connector differs from identity by at most $E=[2(8n+4)R+3]\delta$. Any bond tag selects either such a connector or a minimizing prediction; comparison of its cost with that of identity bounds the latter by $2E$ in chord. These estimates hold for the original measurable branches with their original probabilities. At fixed tags couple the sampled links to the flat identity predictions by the same independent left noises. Conjugation and multiplication by the unitary noise preserve the chord. In the flat frame every tag predicts identity, so averaging with the rough tag probabilities yields precisely the required flat Gram in this comparison. [Patch and score][patch] [Actual transition][step] [Single-cell constants][cell]

For fields supported on a good window the error in the joint form is at most $40\delta(\|x\|^2+\|y\|^2)+32E\|y\|^2$. This uses the bounded path lengths, the norm-one disjoint averages and the fine valence. Crossing kinetic edges of the zero-extended field have their full Dirichlet energy on both sides. Choose $\epsilon$ so this cost is at most $2^{-26}(\|x\|^2+\|y\|^2)$, uniformly in $z$.

For $i=1,\ldots,L$ use the one-dimensional profile $s_i=[2/(L+1)]^{1/2}\sin[\pi i/(L+1)]$, extended by zero. Its translates have squared sum one and adjacent overlap $\cos[\pi/(L+1)]$. Write $\chi_w$ for the translated four-dimensional products, constant on complete nine-cells at both fine and intermediate levels. The mean Gram is diagonal by final cell, $Q_1$ is internal to each such cell, and the mass is diagonal. Their forms localize exactly. For the kinetic bonds the difference between the sum of localized forms and the original is bounded above by
$$
4\big(1-\cos[\pi/(L+1)]\big)\|x\|^2
<\frac{20}{(L+1)^2}\|x\|^2.
$$
Indeed the correction on a crossing fine bond is one minus its overlap times the real covariant endpoint product. Its absolute value is bounded by half the sum of endpoint squared norms times the same factor. Each vertex is incident to at most eight bonds.

### Rank and trace on an arbitrary input

Let $B_U=\sum_{w\ {\rm bad}}\chi_w^2$ on intermediate sites, with a window called bad if its enlarged cube fails the plaquette test. Each bad-window pair still satisfies $\mathcal J_U(\chi_wx,\chi_wy)\ge-(3/2591)\|\chi_wy\|^2$ by the variance square above. Sum the localized bounds and use $\|x\|^2\le3h^{-2}\|y\|^2$ on the physical lift. On the entire intermediate space one obtains
$$
\begin{aligned}
\mathbb E(\operatorname{Re}L_2\mid U)
&\ge (1/64-A)I-(1/64+3/2591)B_U,\\
A&=(1+3/h^2)2^{-26}+\frac{3}{h^2}\frac{20}{(L+1)^2}
=\frac{601203574639441}{1965246181021843456},\\
1/64-1/66-A&=\frac{987932146851341}{5895738543065530368}>1/6000 .
\end{aligned}
$$
In particular completely good fields have a strict gap above $1/66$. Restricting $y$ to vanish on bad-window supports suffices for a codimension bound; the nonlocal Schur lift needs no extra restriction. More sharply, let $\Pi$ be the spectral projection of this conditional mean onto $(-\infty,1/66]$. Multiplying the joint estimate by $\Pi$ and tracing gives
$$
\operatorname{tr}\Pi\le
\frac{1/64+3/2591}{1/64-1/66-A}\operatorname{tr}B_U
<101\operatorname{tr}B_U
\quad\text{if }\operatorname{tr}B_U>0 .
$$
If $B_U=0$ then $\Pi=0$. Each translated window contributes $12\cdot3^4$ to the trace of $\chi_w^2$. Thus $\operatorname{tr}B_U$ divided by the intermediate dimension is precisely the fraction of bad final-cell anchors. This gives a normalized eigenvalue count for the mean at each fixed $U$.

### Periodic covers

If every fine period exceeds $D$, the gauge comparison is on an embedded cube. For a smaller compatible torus, repeat the fixed $U$ on a sufficiently large odd multiple of every period and lift $x,y$ as thermal sections. Each centered first or second cell has distinct children. In one second cell its intermediate sites and internal bonds are distinct even when there are only three intermediate sites in a periodic direction. The marginal needed for that cell Gram uses one frame tag per such site, shared by its incident bonds, and one predictor tag and independent noise per internal bond. The definitions of the frames and predictor probabilities evaluate the periodically lifted fine field on their original patch of the covering lattice. They read exactly the same links and patch functions on every deck copy. As a result $G_U$ has the same cell block on each copy, conjugated only by the thermal local trivialization. This statement identifies each individual expected Gram. The sampled noises in different sheets need not coincide. No cross-cell noise moment occurs because $Q_2^\dagger Q_2$ is a sum of separate row Grams.

Apply the large-cover inequality to the lifted pair and divide by the covering degree. The kinetic form, the first average and both norms descend. The diagonal weight $B_U$ descends as the sum of squares on the deck copies, divided by their number; counting all lifted translates includes repeated windows with their correct multiplicity. By translation on the final-cell lattice each base anchor contributes $12\cdot3^4$ to this descended trace. This gives the same normalized count and allows repeated plaquette images in the probability union bound.

### Pure and marked fine measures

For the original pure Wilson measure at $\beta\ge1$, the [fine Wilson energy bound][cell] gives $\mathbb E S_W/V\le C(1+\log\beta)/\beta$, where $V$ counts fine sites and $S_W$ is the sum of plaquette prices. Each price is half the squared chord. If $w$ is bad, its enlarged cube has total price at least $\epsilon^2/2$. On summing over all window anchors each physical plaquette occurs at most a constant depending only on $D$, also counting duplicate lifts. Thus the expected bad fraction and the expected normalized low count are $O_{J,L}((1+\log\beta)/\beta)$.

The same *averaged count* holds under the three-mass positive fine sampling law. Write $W$ for its sum over sampled masses of the maximum of the absolute bare Pfaffian and the eighteen absolute unnormalized Ward channels, and use $W e^{-\beta S_W}$ with normalization $Z$. For sampling masses in $[-1,0]$, the squared norm of a row of the charged hopping matrix with its onsite term is $(4+m)^2+4<25$. The row Hadamard inequality bounds both the bare Pfaffian and each complementary coordinate Pfaffian by $5^{6V}$. Bounded physical clovers, fixed spin/color multiplicities and the spatial sink sum then give $W\le C(1+V)5^{6V}$. In the even thermal time direction of length $N_t$, the free singular modulus at each momentum dominates $|\sin p_0|$ and
$$
\prod_{j=0}^{N_t-1}|\sin[(2j+1)\pi/N_t]|=2^{2-N_t}.
$$
Indeed the doubled phases run twice over the roots of $z^{N_t/2}+1$. The six Pfaffian powers per momentum therefore give $|P_m(I)|\ge2^{-6V}$. The [weighted one-link interpolation inequality][interpolation] iterated over $4V$ bonds implies $Z\ge2^{-6V}C_\beta^{-4V}$ for every included vacuum, where $C_\beta$ is a fixed constant times $(6+8\beta)^{3/2}$. Relative entropy with respect to product Haar yields
$$
\frac{\beta}{V}\mathbb E S_W
\le \frac{\log[C(1+V)]}{V}+6\log 10+4\log C_\beta .
$$
Fixed source origins can break translation invariance. Summing the window-price bounds first uses the global energy estimate and proves the normalized-count claim without a uniform estimate at a designated window. The sampling masses in this argument may differ from the test mass in $[-1/2592,0]$. This calculation concerns the conditional mean spectrum before sampling an intermediate connection.

[sharp]: sharp_crossover_review.md
[cell]: wilson_mean_gap.md
[interpolation]: ../ward_ensemble/finite_inertia/ward_residues/haar_pfaffian_inverse_moment_review.md
[joint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L102
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L187
[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L34-L74
