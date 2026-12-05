# Physical terminal weights of a microscopic charge and an opposite-charge pair

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. Input main `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Use any incoming neutral field of [the thermal Green estimate](microscopic_defect_zero_modes.md), with massless density $p_0=|\det D_0|^{1/2}>0$. Let $T_b'$ be the **complete** massless terminal density after the changes. For one local signed unit insertion, or two of opposite signs whose centers have periodic graph distance $R$, respectively,
$$
 \frac{T_b'}{p_0}\le C N^{-6},\qquad
 \frac{T_b'}{p_0}\le C(1+R)^{-12}.                                  \tag{1}
$$
The second estimate includes possible exact kernels on the outgoing net-neutral field. A pair of equal signs obeys $T_b'/p_0\le C N^{-12}$ uniformly in the separation when the two buffered insertions are disjoint. All constants may depend on the chosen finite template and the fixed terminal period.

### Relative determinant in the incoming metric

Put $B=|D_0|^{-1/2}$. The operator $BD_0B$ is unitary since the overlap is normal and the incoming field has a gap. The row sum of (1) of [the Green estimate](microscopic_defect_zero_modes.md) gives $\|D_0^{-1}\|\le CN$. Also $\|B\delta_x\|\le C$ on every unit site-spin-color basis vector: its square is at most $\||D_0|^{-1}\delta_x\|=\|D_0^{-1}\delta_x\|$, bounded by square summability of the cubic kernel. Conjugate the outgoing matrix by $B$ and put
$$
 M=B(D'+tQ_b'^*Q_b')B,\qquad t=(bc_b)^{-1},\quad c_b=(1-b^{-1})/2.
$$
Then $T_b'/p_0=c_b^{r/2}|\det M|^{1/2}$, with fixed terminal rank $r=12\cdot32^4$. The marked exponential Wilson bound (2) in that same note and the bounded site columns imply $\|B(D'-D_0)B\|_1\le C k$ for $k$ disjoint templates: expand the kernel in rank-one site matrix units and sum the two exponentials about each changed bond. The contact has trace norm at most $rt\|D_0^{-1}\|\le C_r$. Consequently $M$ differs from a unitary by a trace-norm perturbation of size $Ck+C_r$, also for $k$ depending on $N$. In particular $T_b'/p_0\le C_r e^{Ck}$.

### Four directions per microscopic charge

For a single insertion choose four orthonormal null vectors of the required chirality. For two, first choose four such vectors $\phi_i$ from the *individual* insertion at each center on the **same** incoming field. Each individual overlap is normal, so its right zero vectors are also left zero vectors. The localization bound gives $\|Q_b'\phi_i\|\le C/N$ using even the averaging rows of the final pair. For a pair the change from the individual operator acts only through the other marked neighborhood in the Wilson resolvent identity. Its action on $\phi_i$ therefore has exponentially localized output around that other mark with coefficient at most $C(1+R)^{-3}$. This holds for the adjoint difference as well. Multiplying the output by $B$ still costs a fixed constant per exponential by the bounded site columns. Thus
$$
 \|BD'\phi_i\|+\|BD'^*\phi_i\|\le C(1+R)^{-3}.
$$
For a single insertion this left hand side is zero.

The vectors $B^{-1}\phi_i$ have Gram matrix bounded above and below uniformly for sufficiently separated centers. To verify the lower bound, truncate each cluster to a fixed large radius about its own center. The squared tail norm is at most $C/(1+\text{radius})^2$, so arbitrary combinations of the truncated vectors have a norm bounded below by a fixed multiple of the coefficient norm using the disjoint cores and orthonormality within each single cluster. The small discarded tails preserve the same lower bound for the restriction of each original combination to the union of the cores. If $P$ is the projection on that fixed-size union, $\|PB\|\le C$ by the site columns. Therefore $\|B^{-1}v\|\ge\|Pv\|/C$ on their span. Boundedness of $|D_0|$ gives the upper bound. The same proof works without a separation condition on any four or eight *orthonormal actual* zero modes localized about a union of at most two marked neighborhoods; simply project onto that union with fixed large surrounding radii.

Let $E$ be the span of the transformed vectors. Put $\delta=N^{-3}$ for one defect, and $\delta=(1+R)^{-3}+N^{-3}$ for two. In orthonormal coordinates on $E$, the $E,E$ compression of $M$ has norm at most $C\delta$. Its entries before the bounded Gram change are $\langle\phi_i,D'\phi_j\rangle+t\langle Q_b'\phi_i,Q_b'\phi_j\rangle$. The first term is zero for a single insertion and bounded by $C(1+R)^{-3}$ for a pair by the localized residual. The contact term is bounded by $CN^{-3}$. Each off-diagonal block meeting $E$ has norm at most $C\sqrt\delta$, by the two residual estimates and $t\|B\|\,\|Q_b'\phi_i\|\le CN^{-3/2}$. Multiply $M$ on both sides by the identity on $E^\perp$ and by $\delta^{-1/2}$ on $E$. The resulting matrix is the compression of the original unitary to $E^\perp$, extended by zero, plus a perturbation of bounded trace norm: the complementary perturbation was already bounded, and the three scaled blocks have bounded rank and norm. A contraction plus a trace-norm perturbation $K$ has absolute determinant at most $e^{\|K\|_1}$, by the singular-value bound $s_j\le1+s_j(K)$. Undoing the two determinant multipliers gives $T_b'/p_0\le C\delta^{\dim E/2}$. Since $R\le2N$, dimensions four and eight give (1). For bounded $R$ use the earlier full trace-norm bound and enlarge the constant. Two equal signs give at least eight actual zero modes by index addition; use them with $\delta=N^{-3}$ and the same whole-union localization. More generally $k$ fixed templates of net charge $q$ give $T_b'/p_0\le C_k N^{-6|q|}$ by using $4|q|$ exact null directions.

These are bounds on the undivided physical source, even if the outgoing vacuum vanishes or the outgoing terminal lift is singular. Summing a single change over $O(N^4)$ possible locations costs $O(N^{-2})$ in incoming vacuum units before the change in gauge weight. For opposite signs the sum over relative positions with $R\ge L$ costs at most $C(1+L)^{-8}$ per first center, by summing the twelfth-power bound in four lattice dimensions. [All positions and physical gauge weights](microscopic_defect_position_sum.md).

Signed by OpenAI Codex.
