# Density of small singular values in the sampled second lift

Integrate the final gauge field, use the original fixed patches and set $z_1=b\beta$ for fixed $b>0$. Write $\delta=\max(0,-m)$ on the original small mass interval. For all sufficiently large $\beta$ and fine sides $N$, and all $u>0$ with $\delta+u$ sufficiently small, the expected fraction of singular values of $L_2$ at most $u$ is bounded by
$$
\exp\!\left[-c_b\beta\min\{(\delta+u)^{-2},N^4\}\right].
$$
The same bound holds for the expected fraction of eigenvalues of $\operatorname{Re}L_2$ at most $u$. The constant and the thresholds may depend on the fixed patches and $b$. The probability law may use the absolute joint Pfaffian or any of its nonzero [raw complementary comasses](logarithmic_joint_sources.md).

**A box with at least half its cells bad.** Tile by rectangular blocks of $R$ to $2R$ nine-cells per side, as in the [local integral comparison](logarithmic_joint_sign.md). If a block has at least half its nine-cells bad, its distinct fine plaquette and intermediate noise prices cost at least $\beta A R^4/2$. Choose the two comparison caps to cost at most $\beta AR^4/8$ in the bulk. The crossing-plaquette cost is at most $\beta C_\partial R^3$, and the inverse product of the cap interpolation constants is at most $\exp(CR^4)$, with $C$ independent of $R$. First choose $R_0$ large enough to absorb the boundary cost and then $\beta_0$ large enough to absorb the cap factor. For $R\ge R_0$ and $\beta\ge\beta_0$ the probability of this block event is at most $\exp(-c\beta R^4)$ for a fixed $c>0$.

**The other blocks.** On a block with more than half its cells good, put $f=\|x\|$ sitewise for the fine spinor. Let $\bar f$ be its scalar site average and $M$ the number of fine sites in the block. Writing $G$ for the good sites and using $|G|\ge M/2$ gives
$$
M\bar f^2\le4\|f_G\|^2+4\|f-\bar f\|^2,\qquad
\|x\|^2\le4\|x_G\|^2+5\|f-\bar f\|^2 .
$$
The scalar Neumann graph Laplacian on the fine box has first nonzero eigenvalue at least $4/(18R)^2$, by the path eigenvalues $4\sin^2(\pi/(2L))$ for side length $L$ and the rectangular product. The bond gradient of site norms is bounded by the covariant gradient; its squared energy is at most $2W$ for the internal Wilson half-gradient $W$. Hence $\|f-\bar f\|^2\le(18R)^2W/2$.

With $J_0$ the local massless real joint form and $c_g=121997/4104000$ the good-cell coefficient, splitting off half of each good form gives $W,B^2\le2J_0$ and $\|x_G\|^2\le2J_0/c_g$. Here $B=\|Q_1x-\sqrt3\,y\|$. The contraction of $Q_1$ implies
$$
\|x\|^2\le[8/c_g+5(18R)^2]J_0,\qquad
\|y\|^2\le\tfrac23(\|x\|^2+B^2).
$$
For $R\ge1$, the full joint norm is therefore controlled with coefficient $a_0/R^2$, where
$$
a_0=[4/3+(5/3)(8/c_g+5\cdot18^2)]^{-1}
=365991/1152823688 .
$$

**Counting.** Set $y=0$ on every block with at least half its cells bad. In those blocks the fine-only lower coefficient is $2/49-\delta$. On every other block retain $a_0/R^2-\delta$. Restore the nonnegative interblock bonds and use the first Schur equation. Whenever $a_0/R^2>\delta+u$, the compressed Hermitian form exceeds $uI$. The number of low singular values, and separately the number of low Hermitian eigenvalues, is then at most 972 times the number of final cells in the exceptional blocks. Divide by $972V_2$ and take the expectation. The deterministic volume fractions of all blocks sum to one, giving at most $\exp(-c\beta R^4)$ even if their side lengths are unequal.

Take $R$ to be the integer part of the smaller of $\sqrt{a_0/[2(\delta+u)]}$ and $N/90$. For sufficiently large $N$ and sufficiently small $\delta+u$, the rounded value is at least $R_0$, and the blocks and their fixed collars fit in the torus. Decreasing $c_b$ to allow for rounding yields the claimed bound.

At $m=0$ and fixed $\beta\ge\beta_0$, let $\mu$ be any subsequential weak limit of the expected normalized singular-value measures under the absolute joint law. For fixed $u>0$ use the relatively open interval $[0,u+s)$ with $s>0$ when passing to the weak limit. Then let $s$ decrease to zero. For small $u$ this gives $\mu([0,u])\le\exp(-c_b\beta/u^2)$. Integration of this tail gives
$$
\int s^{-p}\,d\mu(s)<\infty\quad(p>0),\qquad
\int e^{t/s^2}\,d\mu(s)<\infty\quad(0<t<c_b\beta).
$$
These are moments of the limiting density of singular values. The finite-volume estimate retains the explicit $N^4$ cutoff.

[Independent AI scope review](joint_spectral_tail_review.md)
