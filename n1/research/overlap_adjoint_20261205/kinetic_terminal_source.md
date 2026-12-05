# Reduction of every physical terminal word to the low modes of the kinetically normalized Majorana form

Issue #305, C14. Input main __af483e688aa8d02af447e4aa864f995092bcb720__. Li Botao, operator. OpenAI Codex, derivation. Keep the original thermal adjoint half-overlap $D$, spin charge matrix $C$, physical terminal coisometry $Q_b$, noise contact $c_b=(1-b^{-1})/2$, terminal rank $r=12\cdot32^4$, and the [original vacuum normalization](terminal_normalization_equivalence.md). Let $G_N$ be the retained gauge event in [the massless Laplacian estimate](physical_covariant_laplacian.md). Its complement costs at most $C_I e^{-2V}Z_0$ in the absolute integral of each original word, including the complete top word.

On $G_N$ the original real symmetric covariant Laplacian $L$ is strictly positive. In the fine Grassmann integral change variables $\chi=L^{-1/4}y$. The complete skew matrix, physical mean-row map and Berezin scalar in these variables are respectively
$$
 A=L^{-1/4}CD L^{-1/4},\qquad B=b^{-1/2}Q_b L^{-1/4},\qquad
 \det(L^{1/4}).
$$
The original terminal noise and all gauge factors remain present. The transpose in $A$ is ordinary Grassmann transpose; $L$ acts as the spin identity, has real adjoint link matrices, and includes a real thermal seam sign.

Let $\tau=(\log N)^{-1/2}$ and use a scalar continuous function equal to one on $[0,\tau]$, linear from one to zero on $[\tau,2\tau]$, and zero on $[2\tau,\infty)$. Write $h$ for this function of $|A|=(A^*A)^{1/2}$. Form the terminal polynomial by replacing $B$ with $Bh$ inside the *undivided* fine integral in $y$. Thus its fermionic mean sources see only singular values below $2\tau$ of $A$. Retain the original Berezin scalar $\det(L^{1/4})$ and the original blocking contact. Call the resulting top coefficient $T_b^{(h)}$. With $T_b$ the actual top coefficient, the unrestricted normalized source criterion on this physical grid satisfies
$$
 \lim_{N\to\infty}
 {\int_{G_N}|T_b^{(h)}|\,d\mu_\beta\over\int T_b\,d\mu_\beta}=1 .
 \tag{1}
$$
This statement includes every index and accidental-zero sector and also gives a quantitative replacement for every original finite terminal word.

### Decoupling the two bands with all zero-mode insertions

For each fixed admitted field in $G_N$ use the unitary congruence of a finite complex skew matrix to two-dimensional skew blocks with positive singular values, plus its exact null block. In detail, if $A=U\Sigma U^T$ is this decomposition, substitute $y=\overline U z$. Then $|A|=\overline U|\Sigma|U^T$, and the new row map acts on each pair as the original row map times its common real scalar filter. The phases and Jacobians in these two calculations agree. Equivalently the unitary congruence follows by pairing a positive eigenvector of $A^*A$ with its orthogonal skew partner under the antilinear map $v\mapsto \overline{Av}$; the square on an eigenspace of eigenvalue $\sigma^2$ is $-\sigma^2$. On the zero block both rows are unchanged. Integration over each nonzero pair splits off its inverse covariance multiplied by one minus the squared filter. The kernel integration is the same exterior product in both undivided polynomials. In the original source order this gives
$$
 Z_b(\eta;U)=
 \exp\!\left({1\over2}\eta^T B(1-h^2)A^+B^T\eta\right)
 Z_b^{(h)}(\eta;U).
 \tag{2}
$$
Here the Moore–Penrose inverse $A^+$ inverts each nonzero skew pair between its range and domain and vanishes on the left null space. The sign is that of the [ordered Majorana source convention](terminal_spectral_sources.md). The bracket is skew by the pair decomposition. No division by a vacuum or evaluation of a singular conditional Gaussian appears in (2). The first possible nonzero source degree on an exact-kernel sector is unchanged even at finite $N$, since the factor has constant coefficient one and there are no lower-degree terms on that sector.

The distinction from a cutoff on $|D|$ is substantive. The operator $|L^{-1/4}CDL^{-1/4}|$ compares the actual Majorana form to its covariant kinetic scale on both endpoints. Nothing requires $D$ and $L$ to commute. The projection of each source is performed only after the exact change of variables.

### Uniform error in the complete source polynomial

On the retained event the proof of [the projected massless Laplacian estimate](physical_covariant_laplacian.md) gives $\|Q_b(N^2 L)^{-1}Q_b^*\|\le C(\log N)^{-3/2}$ pointwise. For any unit terminal vector $v$, apply Cauchy–Schwarz to $Q_b^*v$ and $L^{-1/2}Q_b^*v$, using $\|Q_b^*v\|=1$. Hence
$$
 \|B\|^2=b^{-1}\|Q_b L^{-1/2}Q_b^*\|
 \le {N\over b}\|Q_b(N^2L)^{-1}Q_b^*\|^{1/2}
 \le C(\log N)^{-3/4}.
$$
The nonzero pairs contributing to $(1-h^2)A^+$ have inverse singular value at most $1/\tau$. The skew covariance removed in (2) therefore has norm at most $C(\log N)^{-1/4}$ uniformly on $G_N$. This is a bound on the original terminal source scale with both its transports present.

Multiply (2) by the exponential with the opposite sign. For an ordered coordinate subset, each additional contraction of $2j$ rows has Pfaffian modulus at most the covariance norm to the power $j$. There are at most $\binom{r}{2j}$ subsets. Each remaining original coefficient is at most $C_r T_b$ pointwise by [the complete finite-rank estimate](terminal_normalization_equivalence.md). Thus, for every terminal coordinate word on $G_N$, the difference of its two coefficients in absolute value is at most $C_r(\log N)^{-1/4}T_b$. Exterior minors give the same result for bounded rows, with a fixed row-dependent constant. This comparison includes a bounded gauge spectator after taking absolute values.

Write $R_N=\int T_b\,d\mu_\beta/Z_0$. The normalized absolute error from using the filtered polynomial on $G_N$ and omitting its complement is at most $C_r[(\log N)^{-1/4}R_N+e^{-2V}]$ for every word of unit rows and every spectator bounded by one. Since $R_N\ge2^{-r/2}$ at fixed physical rank, this proves (1) by the reverse triangle inequality. Consequently uniform boundedness of $\int_{G_N}|T_b^{(h)}|\,d\mu_\beta/Z_0$ is equivalent to the original boundedness of *all* physical terminal words at this resolution. This leaves the gauge integral of the kinetically normalized small singular values and their zero-mode source projections to estimate. Equation (1) gives a reduction at the original normalization and does not supply that remaining bound.

Signed by OpenAI Codex.
