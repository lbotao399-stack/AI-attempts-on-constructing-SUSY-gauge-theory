# The inverse-coupling mass window at every funded prefix

Keep the fine Wilson operator, original fine sources, signed clamped orientation, terminal determinant and physical odd-ratio kernels of the [funded calendar calculation][funded]. Write $N$ for the fine side in sites, $L$ for the total spatial factor of a nonempty prefix, $\ell$ for its final factor and $B=\lfloor\sqrt{1+\beta}\rfloor$ for the curvature-test box size. At fixed physical period $\beta/\log N\to11/(3\pi^2)$. All bounds below hold for $m\ge-g$ with $g=c_0/(1+\beta)$ and a fixed sufficiently small $c_0>0$.

### The support of a terminal row

At factor $\ell_i$ each coarse row has columns only on the centered cube of $\ell_i^4$ children. A path transport maps the vector at its endpoint into the color space at its center. The intermediate gauge field, the averaging over paths and a thermal seam sign change its matrix coefficient. For successive odd factors, the original fine coordinates of the composed row at $X$ are of the form $LX+z_1+\ell_1z_2+\cdots+(\ell_1\cdots\ell_{j-1})z_j$, with each coordinate of $z_i$ between $-(\ell_i-1)/2$ and $(\ell_i-1)/2$. In each coordinate, reduction modulo the first factor determines $z_1$ uniquely. Dividing out that factor and iterating determines all remaining coordinates. The endpoint offsets are precisely the integers between $-(L-1)/2$ and $(L-1)/2$. Projection to the periodic fine lattice gives a partition by terminal $L^4$-site cells.

The site covariance remains block diagonal, since disjoint children eliminate every cross-site block of $Q c_{\rm prev}Q^\dagger$. Each row of $c_L^{-1/2}Q_L$ is consequently supported on its own terminal cell; each has norm at most $\sqrt\ell$. A charge-pair basis can be chosen separately inside each site's twelve-dimensional spin-color space. The bare charge and its inverse are unitary and site local. These properties require no identification of the sampled intermediate gauge links with products of fine links. [Odd-ratio averaging][odd] [Gaussian composition][composition]

### Inverse compressed to one cell

Let $A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L$ and $K=(A+A^\dagger)/2$. On the [bare rectangle good event][bare] the fine covariant half-gradient $W=\operatorname{Re}D_W(0)$ obeys $W\ge4gI$ if $c_0\le c_*/4$. Thus $K\ge W/2+gI$. For a fine spin-color vector $f$, set $|f|(x)=\|f(x)\|$. The covariant bonds have unitary transports, including at the antiperiodic seam. Their quadratic forms dominate the corresponding scalar bond squares of the site norms. Hence, writing $W_0$ for the ordinary periodic scalar half-gradient,
$$
\begin{aligned}
\langle f,K^{-1}f\rangle
 &=\sup_u\{2\operatorname{Re}\langle f,u\rangle-\langle u,Ku\rangle\}\\
 &\le\langle |f|,(gI+W_0/2)^{-1}|f|\rangle .
\end{aligned}
$$
The supremum after replacing $u$ by its site norms is bounded by the unrestricted scalar variational supremum.

Suppose $f$ is supported on at most $L^4$ sites. Each coefficient of the unitary scalar Fourier transform of $|f|$ is bounded by $(L/N)^2\|f\|$, by Cauchy–Schwarz. Use centered integer Fourier labels $k$ with maximum coordinate magnitude $|k|_\infty\le N/2$. The eigenvalue of $W_0/2$ is $\frac12\sum_{\mu\;\mathrm{directions}}[1-\cos(2\pi k_\mu/N)]\ge c|k|_\infty^2/N^2$. The zero mode contributes at most $L^4\|f\|^2/(gN^4)\le L^2\|f\|^2$ when $gN^2\ge1$ and $L\le N$. The shell $|k|_\infty=t\ge1$ has at most $Ct^3$ terms. After division by $\|f\|^2$, the total contribution of the nonzero modes with $t\le N/L$ is at most
$$
C(L/N)^4 N^2 \sum_{\substack{1\le t\le N/L\\\mathrm{Fourier\ shells}}} t\le CL^2 .
$$
For $t>N/L$ the inverse multiplier is at most $CL^2$; Parseval controls the sum. In particular the site-space projection $P_X$ on any terminal cell satisfies
$$
\|P_XK^{-1}P_X\|\le\min(g^{-1},C L^2).
$$
The same estimate holds for a complex row, its transpose or conjugate, and after the action of the site-local unitary charge. At fixed physical period $gN^2\ge1$ holds eventually.

### Mixed fine sources

Fix an ordered list of an even number of source slots before varying the gauge field. Each slot either accepts every complex unit row or accepts every complex unit row supported in one specified terminal cell. The supremum of the absolute alternating tensor evaluated on these choices is a fixed seminorm on the finite coefficient tensor space. Each slot can be chosen independently; linear dependence gives a zero evaluation. The degree-$24$ conditional rectangle proof for the partially deleted matrix therefore applies with this seminorm, or its norm on the quotient by its kernel. The terminal rows may be selected as functions of the history because each pointwise choice belongs to the predetermined unit ball for its site. A supremum restricted solely to the sampled rows would not supply this conditional estimate.

For complex rows $v_i$ put them in a matrix $V$. The normalized Wick coefficient is $\operatorname{Pf}(VA^{-1}C_f^{-1}V^T)$ with $C_f$ the physical charge matrix. The literal transpose occurs in this bilinear alternating contraction. The adjoints below compute Euclidean norms. With the self-adjoint $T=(A-A^\dagger)/(2i)$,
$$
D=K^{1/2}A^{-1}K^{1/2}=(I+iK^{-1/2}T K^{-1/2})^{-1},\qquad \|D\|\le1 .
$$
If the list has length $p$, the determinant of $(VK^{-1/2})D(K^{-1/2}C_f^{-1}V^T)$ is bounded by the products of the lengths of the $p$ rows of its first factor and the $p$ columns of its last factor. Indeed the exterior power of the contraction has norm at most one, and Hadamard bounds the two exterior-vector norms. Taking the square root gives
$$
\big|\operatorname{Pf}(VA^{-1}C_f^{-1}V^T)\big|
\le\prod_{\substack{1\le i\le p\\\mathrm{source\ slots}}}
\big(\|v_iK^{-1/2}\|\,\|K^{-1/2}C_f^{-1}v_i^T\|\big)^{1/2}.
$$
Hence each free slot has weight $g^{-1/2}$ and each cell slot has weight $w=\min(g^{-1/2},CL)$. This proof covers nonorthogonal complex sources and does not commute the charge through $K$.

### Deleting and restoring the affected sites

In each finite system maximize the fully clamped and contact-weighted integral of the fixed mixed seminorm, divided by the product of its slot weights, over all even lengths up to $12N^4$, all choices of free slots and all geometric cell assignments. Denote this finite maximum by $M$. The empty list gives the absolute vacuum integral $I_0$. Give every list longer than the fine dimension value zero. On good fields each normalized seminorm is bounded by the vacuum integrand by the Wick estimate.

At a chosen rectangle use the deterministic affected terminal sites in the [common-randomness construction][local]. Inserting $k$ deleted charge pairs appends exactly two fixed cell labels per pair. After removing the deterministic factor $(\ell/L)^k$, their normalized rows have norm at most one. Expanding in the reverse direction costs the same. Between the two expansions apply the exceptional-rectangle estimate to the partially deleted tensor with its now fixed slot list. Restoring the determinant costs at most $(1+3/(2\ell))^{r_B}$ for two or more steps. Here $r_B$ is the number of deleted pairs. Summing the two binomial expansions against $M$ gives the per-rectangle factor
$$
4^{-B^4/81}(1+3/(2\ell))^{r_B}(1+\ell w^2/L)^{2r_B}.
$$
The one-step determinant is constant and $\ell/L=1$. No factorial depends on the number of original fine sources; appended rows remain ordered. Thus $M\le I_0+\lambda M$, with $\lambda$ bounded by the sum of these factors over at most $N^4$ rectangles.

For two or more steps the affected pairs obey $r_B\le C[(B/L)^4+(J+4)^4]$, where $J$ is the terminal patch order. For the first term use $\ell w^2/L\le C\ell L\le CL^2$. Its cost in $\log\lambda$ is at most $CB^4\log(2+L)/L^4$. For the second term use $\ell/L\le1/\ell$ and $w^2\le1/g$. The [fitted logarithmic cost][fits] gives $(J+4)^4\le C(1+\log^2\ell)$, and
$$
(1+\log^2\ell)
\big[\log(1+3/(2\ell))+2\log(1+1/(\ell g))\big]
\le C\log^3(2+\beta).
$$
For $\ell\le(2+\beta)^2$ this follows by bounding each factor. For larger $\ell$ use $C(1+\beta)(1+\log^2\ell)/\ell$. At one step $r_B\le C[1+(B/L)^4]$, so the same volume term applies and the constant part costs $C\log(2+\beta)$ by $w^2\le g^{-1}$. Consequently
$$
\log\lambda\le4\log N-\frac{\log4}{81}B^4
+C B^4\frac{\log(2+L)}{L^4}+C\log^3(2+\beta).
$$
The first factor of the history tends to infinity by the deep-stage condition and logarithmic cost. Every nonempty prefix has a product at least that large. Uniformly over prefixes, the positive volume correction divided by $B^4$ tends to zero. It follows that $\lambda\le e^{-c\beta^2}$. By $M\le I_0/(1-\lambda)$, the negative-sign probability is at most $\lambda/(1-\lambda)$ and the absolute original $2q$-row comass integral divided by the common signed vacuum is at most $g^{-q}/(1-3\lambda)$. This proves the full $c_0/(1+\beta)$ window at every nonempty prefix at fixed physical period.

For an original fine row supported on an arbitrary nonempty set of $s$ fine sites, the Fourier calculation uses only its cardinality. Taking the real parameter $s^{1/4}$ in place of $L$ gives the row weight $\min(g^{-1/2},Cs^{1/4})$. Enlarge the finite list of possible slot assignments to include these specified support sets. Only terminal-cell slots are appended in both Berezin expansions, so $\lambda$ is unchanged. The product of these improved weights divided by $1-3\lambda$ bounds each signed-normalized integral of the mixed absolute comass. A row supported at one fine site costs a constant independent of $\beta$.

For the [bounded-radius ratio-three sequence][local] with $4\log N=K\beta$, $r_B\le C[1+(B/L)^4]$ at every depth. The per-pair logarithmic cost multiplying $B^4/L^4$ is bounded by $C\log(2+L)$, independently of the curvature threshold constant. At threshold $h=\eta/\sqrt{1+\beta}$ the proof of the bare tube bound gives the original rectangle probability at most $(2\sqrt{C_{\rm tube}}\eta)^{B^4/81}$. Choose $\eta>0$ sufficiently small that $-\log(2\sqrt{C_{\rm tube}}\eta)/81$ exceeds $1+C\sup_{L\ge3}\log(2+L)/L^4$. Then fix $c_0\le[4(2592\eta^{-2}+650)]^{-1}$. The constant part of $r_B$ costs at most $C\log(2+\beta)$ and $gN^2\ge1$ eventually. Thus the full inverse-coupling window and $e^{-c\beta^2}$ error also hold at every nonempty depth of this bounded-radius model.

[funded]: funded_october_clamped_sources.md
[bare]: ../ward_ensemble/bare_wilson_plaquette_gap.md
[local]: october_local_terminal_deletion.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[fits]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L88-L118
