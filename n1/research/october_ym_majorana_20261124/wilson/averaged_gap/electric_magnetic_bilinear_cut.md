# Nine electric–magnetic clover correlations at the physical Ward separation

Issues 85 and 149, Wilson–Majorana B08/C14. Li Botao, human operator. OpenAI Codex calculation on `7b4b52cf6309354e63489009bdc02486cfc42303`. Use the original normalized thermal Wilson–Majorana law at $\beta=4\log N/K$, fixed $K>0$ and $3\mid N$. The two mass choices below are $m=1/2592$ and $m=-12/(25\beta)$ on its admitted tail.

Use the complete original site clovers, with time axis 0 and $B=(F_{23},F_{31},F_{12})$ in the positive spatial orientations. For a real $3\times3$ array $H$ with squared entry sum one, insert
$$
 Q_H(x)=\beta\sum_{\substack{i,j=1,2,3\\\mathrm{spatial\ polarizations}}}
 H_{ij}\,F_{0i}(x)\cdot B_j(x).
$$
The scale $\beta$ places each curvature in the $\sqrt\beta F$ units of the [four-leaf calculation](commutator_ribbon_and_clover.md). Write $C_N(r)[H,H]=-\langle Q_H(0)Q_H(re_0)\rangle_m$ for the real quadratic form at the same spatial site. Spatial inversion gives $\langle Q_H\rangle_m=0$ exactly. For both masses and all sufficiently large allowed periods,
$$
 \lambda_{\min} C_N(N/3)>0,\qquad
 \lim_{N\to\infty}\|C_N(N/3)\|=0,\qquad
 \lim_{N\to\infty}\frac{\log\lambda_{\min} C_N(N/3)}{N}=0 . \tag{1}
$$
The minimum and norm refer to the nine real polarizations with their Frobenius inner product. In particular all nine unreflected equal-polarization correlations are strictly negative at the physical separation. The observable is an even gauge insertion. The B08 Ward numerator uses separated odd clover–gluino sources.

**One-color clover kernels.** For spatial momentum $k$ with normalized Haar measure $d^3k/(2\pi)^3$ on $[-\pi,\pi]^3$, put $b_i=1-\cos k_i$, $h=1+b_1+b_2+b_3$, $B_*=b_2+b_3$, and $I_r=(h-\sqrt{h^2-1})^r/\sqrt{h^2-1}$. The spatial momentum origin has measure zero. Integrating the [original clover symbols](commutator_ribbon_and_clover.md) over the temporal momentum gives at $r\ge2$
$$
 C_E(r)=-\int(1+\cos k_1)B_*(1+h) I_r\,\frac{d^3k}{(2\pi)^3},\qquad
 C_B(r)=\int(1+\cos k_2)(1+\cos k_3)B_* I_r\,\frac{d^3k}{(2\pi)^3} . \tag{2}
$$
Here $C_E,C_B$ are the one-color Maxwell covariances in planes $01,23$. The Fourier coefficient of $1/(h-\cos k_0)$ is $I_r$. The electric numerator also produces a polynomial of degree one in $\cos k_0$, which vanishes at these Fourier orders. Thus $C_E(r)<0<C_B(r)$. For $k=q/r$, the rescaled integrands for $r^4 C_B$ and $-r^4 C_E$ have the same limit. Since $\operatorname{arcosh} h\ge c|k|$, $\sqrt{h^2-1}\ge c|k|$ and $B_*\le |k|^2/2$, an integrable bound on the expanding domain is $C|q|e^{-c|q|}$. The limiting integral is
$$
 \int_{\mathbb R^3}\frac{2(q_2^2+q_3^2)}{|q|}e^{-|q|}\frac{d^3q}{(2\pi)^3}
 =\frac{2}{3\pi^2}\int_0^\infty s^3e^{-s}\,ds=\frac4{\pi^2}.
$$
At a purely temporal offset, spatial inversion kills every mixed electric–magnetic covariance. Axis reflections kill all distinct electric–electric and magnetic–magnetic entries. Spatial permutations make each remaining diagonal equal within its family. In Wick's formula the across-site electric and magnetic pairings leave three equal color terms. Consequently for fixed $r\ge3$, in operator norm,
$$
 \lim_{N\to\infty}C_N(r)=-3 C_E(r) C_B(r)\, I_9,
 \qquad \lim_{r\to\infty}r^8[-3 C_E(r) C_B(r)]=48/\pi^4 . \tag{3}
$$
The positive-mass [four-face estimate](positive_mass_ribbon_fourth_moment.md) applies after expanding the four cyclic leaves in each clover and gives error $C_{m,\gamma}\beta^{-\gamma}$ at $r\le c\beta^{1/20}$ for every $0<\gamma<1/11$. For the negative running mass, joint convergence at fixed offsets follows from the [absolute curvature theorem](../signed_window/full_absolute_curvature_law.md) after transporting the faces to one root. Color inner products within each site remove this auxiliary transport. The [uniform absolute source moments](../../october/fine_clover_mean_map.md) allow truncation of this fourth-degree polynomial, and the [signed-to-absolute normalization estimate](../../october/inhomogeneous_angular_frame_tails.md) removes the truncation in the signed law. The negative-mass use of (3) takes $N\to\infty$ at fixed $r$.

**Signed thermal insertion.** In the kinetic-centered transfer convention let $T$ be the transfer, $P$ the physical Gauss projection and $Z_m=\operatorname{Tr}(PT^N)$. In the [exact temporal clover insertion, Eq. (1)](../../../wilson_temporal_clover_sources/README.md) the factor $\beta$ of $Q_H$ cancels the derivative coefficient $1/\beta$. The operator for each term is the anticommutator of a skew link derivative and the kinetic-centered insertion of the real magnetic clover component. The magnetic multiplier commutes with the spatial gauge and Fock density before kinetic centering. Its centered insertion is self-adjoint. After contracting all color and polarization entries, the operator $A_H$ is skew-adjoint on the physical space. At finite cutoff the differentiated kinetic factors are bounded by their factorial representation decay. The Gauss projection encloses the contracted source. For disjoint marked slabs $3\le r\le N-3$,
$$
 C_N(r)[H,H]=\frac{\operatorname{Tr}(P T^{N-r-1} A_H^* T^{r-1}A_H)}{Z_m}
 =\frac1{Z_m}\sum_{\substack{i,j\\\mathrm{physical\ transfer\ states}}}
 \lambda_i^{N-r-1}\lambda_j^{r-1}\,|(A_H)_{ji}|^2 . \tag{4}
$$
Here $\lambda_i$ are transfer eigenvalues. The adjoint accounts for the minus sign in $C_N$. Equation (4) gives a nonnegative log-convex function of $r$, symmetric under $r\mapsto N-r$ by skew-adjointness. The calculation uses the original antiperiodic seam even on the negative running family.

**Propagation.** At fixed sufficiently large integer $L$, (3) gives $C_N(2L)[H,H]\ge cL^{-8}$ and $C_N(2L)[H,H]/C_N(L)[H,H]\ge2^{-9}$ uniformly in unit $H$ for all sufficiently large $N$. The limiting ratio tends to $2^{-8}$. On the positive mass family one can instead use $L=\lfloor\beta^p\rfloor$ for any $0<p<1/88$ by choosing $8p<\gamma<1/11$. Consecutive ratios are increasing and are at most one through the midpoint. At $t=N/3\ge2L$ the resulting bounds are
$$
 cL^{-8}2^{-9(t-2L)/L}\le\lambda_{\min} C_N(t)\le\|C_N(t)\|\le C L^{-8}.
$$
For the negative mass, first take the lower logarithm divided by $N$ with $L$ fixed, then send $L\to\infty$. This proves (1). [Independent transfer audit](physical_clover_bilinear_gram_review.md)

**Transported color product.** Against the lower $F_{01}\times F_{23}$, insert the upper $F_{01}\times F_{23}$ transported back by the straight temporal path in the adjoint representation. Wick's two color contractions now give $6 C_E(r)C_B(r)$ for the $\beta^2$-scaled signed expectation. On the positive-mass family, multiplying also by $r^8$ and taking $r\to\infty$, $r\le\beta^p$, $0<p<1/88$, gives $-96/\pi^4$. Every common-root path in the four-face comparison has total length at most $2r+C$ when the lower products are paired with the upper ones. [Independent integral and contact calculation](separated_clover_cross_review.md)
