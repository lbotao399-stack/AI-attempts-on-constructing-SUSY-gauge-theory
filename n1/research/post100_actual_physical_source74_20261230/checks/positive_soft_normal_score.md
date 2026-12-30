# Independent soft normal resolvent score identity

Let $A_v=(1-v)D^*D+vI>0$ and $B=I-D^*D\ge0$, so $vB\le A_v$. For any nested mass-independent orthogonal projections $P_i$ with $P_0=I$ and nonincreasing $\lambda_i>0$, define $K_i=(A_v+\lambda_iP_i)^{-1}$. Then $K_i-K_{i-1}\ge0$ by inverse monotonicity, and
$$K_i-K_{i-1}=K_{i-1}(\lambda_{i-1}P_{i-1}-\lambda_iP_i)K_i.$$
The rank is at most $\operatorname{rank}P_{i-1}$. The terminal remainder $A_v^{-1}-K_s\ge0$ has rank at most $\operatorname{rank}P_s$ and is bounded above by $A_v^{-1}$. Consequently $vB^{1/2}(A_v^{-1}-K_s)B^{1/2}\le I$ (because $vB\le A_v$), so
$$0\le \frac{v}{4}\operatorname{Tr} B(A_v^{-1}-K_s)\le\frac{\operatorname{rank}P_s}{4}.$$
The full score $(v/4)\operatorname{Tr}BA_v^{-1}$ is exactly the sum of the initial $K_0$ term, the successive resolvent differences and the terminal remainder. This does not require differentiation of an inherited Schur complement. If a genuine high estimate gives $K_i\le C R_i^2 I$, then the positive high score is at most $(C v R_i^2/4)\operatorname{rank}P_{i-1}$. Actual exponential locality and variance in the interacting gauge measure are independent requirements.

The replay tests 1,000 positive finite pencils including massless zero eigenvalues and multiple nested ranks; the calculation does not sample or approximate the physical continuum theory.

For the desired soft gap, suppose $A_v$ has high-subspace lower bound $g I$ on $\ker P$ and trial upper bound $C_0 P$ on the range of $P$. Writing $x=h+l$, one has
$$g\|h\|^2\le \|A_v^{1/2}h\|^2\le 2\langle x,A_vx\rangle+2C_0\|l\|^2.$$
It follows that $\|x\|^2\le \max(2/g,(1+2C_0/g)/\lambda)\langle x,(A_v+\lambda P)x\rangle$. In particular if $g\asymp R^{-2}$ and $C_0,\lambda\asymp R^{-2}$, the regularized gap has the same order without multiplying one-scale constants. With only $C_0\le 1$, a fixed $\lambda>0$ still yields a gap of order $g$, although the required scale-local weighted derivative estimates may become harder. This proves the abstract implication, not the actual bare nested Poincaré estimates.

## Adaptive local penalty without nested projections

For a genuine partition of unity in squares $\sum_y\chi_y^2=I$, local positive compression $A_y$ and $A=D^*D$, let $E_y$ project onto heights below $\lambda_R=\kappa/R^2$. Assume the actual IMS bound $\sum_y\|D\chi_y x\|^2\le2\langle x,Ax\rangle+(C/R^2)\|x\|^2$ on the original field. With
$$\Pi_R=\lambda_R\sum_y\chi_yE_y\chi_y\ge0,$$
the local spectral inequality gives $\lambda_R I\le2A+(C/R^2)I+\Pi_R$. Choosing $\kappa>C$ proves a deterministic regularized floor for $A_v+\Pi_R$ at $0<v\le1/2$, with no assumed global high projection gap. Also $\|\Pi_R\|\le\lambda_R$, $\operatorname{rank}\Pi_R\le\sum_y\operatorname{rank}E_y$. One may replace $E_y$ by a spectral cutoff equal to one below $\lambda_R$ and in $[0,1]$ with zero above a larger threshold; the same floor and a rank bound using the enlarged threshold hold.

No monotonicity across adaptive penalties is required for the exact telescoping score. The final soft-correction bound still holds by inverse monotonicity in the single positive penalty, and each internal difference uses the exact resolvent identity with $\Pi_{i-1}-\Pi_i$, which need not be positive. The actual expected local low Ritz rank, spatially complete source and physical interacting variance of those terms remain separate. This is an exact finite geometric receiver, not an all-depth physical probability proof.
