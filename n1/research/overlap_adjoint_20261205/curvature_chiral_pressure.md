# Exact chiral reduction and the fieldwise pressure of its eliminated factor

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), original thermal adjoint overlap, C14/C15. Input main `5e0e6f2e3e51f0a328380e0d702810aa45a249cb` and [curvature-cell source](local_curvature_source.md), blob `1d8e7bbf3164273d50fe6360394a9f623728f4fe`. Li Botao, operator. OpenAI Codex `thermal_scope`, derivation. Write $D$ for the original massless half-overlap, $G$ for its real symmetric spin-independent curvature-cell matrix, $A=D+G^2$ and $S=1-GA^{-1}G$. The normalized Pfaffian of an operator $X$ with the original charge transpose is $p_X=\operatorname{Pf}(CX)/\operatorname{Pf}(C)$.

Put $B=(1+G^2)^{1/2}$. Then $BSB$ equals the identity on $\ker G$, preserves the active space $\operatorname{ran}G$, and satisfies the original massless Ginsparg–Wilson equation there with the full physical index. Its eliminated scalar is $p_A/\det B$. On all admitted fields
$$
 0\le p_D\le p_A/\det B\le1,\qquad p_D=(p_A/\det B)p_{BSB}.
                                                                    \tag{1}
$$
Let $V=N^4$, $N=32b$, $b=3^j$, $\beta=4\log N/K_0$, and let $\ell$ be the least ternary power at least $\beta^{1/4}$. For every fixed $A_0>0$ and every sufficiently fine lattice the following holds simultaneously on all fields with original Wilson energy $E=S_W/4\le A_0V/\beta$:
$$
 \left|\log\frac{p_A/\det B}{p_D(1)}\right|
     \le C_{A_0}V\beta^{-1/6}.                                     \tag{2}
$$
Here $p_D(1)$ is the free thermal Pfaffian at identity links. With $d\mu_\beta$ the original unnormalized gauge measure, $Z_1=\int d\mu_\beta$ and $Z_0=\int p_D\,d\mu_\beta$, the same family satisfies
$$
 \left|\log\frac{\int (p_A/\det B)\,d\mu_\beta}{p_D(1)Z_1}\right|
 \le C V\beta^{-1/6},\qquad
 0\le\log\frac{\int (p_A/\det B)\,d\mu_\beta}{Z_0}
 \le C V\beta^{-1/40}.                                             \tag{3}
$$

## Chiral action, source and Berezin factor

Write $K=GA^{-1}G$. Hermitian real parts give
$$
 \operatorname{Re}K-K^*K
  =G A^{-*}(\operatorname{Re}A-G^2)A^{-1}G
  =(DA^{-1}G)^*(DA^{-1}G).
$$
Here $\operatorname{Re}D=D^*D$ in the half-overlap normalization. Also $DA^{-1}G=(A-G^2)A^{-1}G=GS$. Since $S=1-K$, the identity gives
$$
 \operatorname{Re}S=S^*(1+G^2)S,\qquad
 \operatorname{Re}(BSB)=(BSB)^*(BSB).                              \tag{4}
$$
Thus $2BSB-1$ is unitary in finite dimension. The matrix $B$ is real, symmetric, cell diagonal and spin independent. The original chirality matrix $\mathrm{chir}$ commutes with $B,G$, and $D^*=\mathrm{chir}\,D\,\mathrm{chir}$ gives $(BSB)^*=\mathrm{chir}\,(BSB)\,\mathrm{chir}$. Multiplying (4) by $\mathrm{chir}$ on the left yields
$$
 \mathrm{chir}\,(BSB)+(BSB)\,\mathrm{chir}
      =2(BSB)\,\mathrm{chir}\,(BSB).
$$
Ordinary charge transposition and spin reality are inherited as well. The map $v\mapsto B^{-1}Gv$ is an isomorphism from $\ker D$ to $\ker(BSB)$ by the [curvature-cell kernel identity](local_curvature_source.md). It commutes with chirality and preserves each chiral multiplicity. For any normal half-overlap-circle operator with chiral Hermiticity, chirality interchanges the orthogonal nonreal conjugate eigenspaces, and $1-z$ vanishes at the real eigenvalue $z=1$. Its index trace is therefore the chirality trace on the kernel. It follows that $\operatorname{Tr}[\mathrm{chir}(1-BSB)]=\operatorname{Tr}[\mathrm{chir}(1-D)]$ on every field. The complement of $\operatorname{ran}G$ contributes zero.

In the auxiliary undivided Grassmann integral substitute $\lambda=B\chi$. The charge commutes with $B$ and the Berezin Jacobian is $(\det B)^{-1}$. The resulting action is $C BSB$ and the mean row is $b^{-1/2}Q_b A^{-1}G B$. The original contact and the additive source exponent $\eta^T Q_b A^{-1}C^{-1}Q_b^T\eta/(2b)$ of the [ordered source identity](local_curvature_source.md) stay present. Integrating the identity on $\ker G$ has normalized factor one. This proves the factorization in (1) without division by any massless vacuum coefficient.

For its inequalities, $BSB$ is an accretive contraction by (4), so $0\le p_{BSB}\le1$ by real-structure-preserving continuation from the identity. The other scalar $p_A/\det B$ is the normalized Pfaffian of $B^{-1}AB^{-1}$ by charge congruence. It is strictly positive by accretivity and reality. The column with upper block $B^{-1}$ and lower block $G B^{-1}$ is an isometry from the fine space to its double. Its compression of $\operatorname{diag}(D,1)$ equals $B^{-1}AB^{-1}$. Compression of this contraction gives the upper bound one in (1).

## Fieldwise two-sided log bound

On the action shell the [cell count and coercivity](local_curvature_source.md) give $\operatorname{rank}G\le C_{A_0}V/\beta$, $\|G\|\le C$ and $\operatorname{Re}A\ge \ell^{-2}/28$. Consequently every singular value of $B^{-1}AB^{-1}$ belongs to $[h,1]$ with $h=c\beta^{-1/2}$ for a sufficiently small fixed $c>0$, since $\ell<3\beta^{1/4}$. Also
$$
 B^{-1}AB^{-1}-D
 =(B^{-1}-1)D B^{-1}+B^{-1}G^2 B^{-1}+D(B^{-1}-1).
$$
The first two terms take values in $\operatorname{ran}G$, and the last term has rank at most $\operatorname{rank}G$. Thus the two singular counting functions differ by at most $2\operatorname{rank}G$ at every threshold: intersect each trial singular subspace with the kernel of the difference and apply min–max in each direction. Integrating this inequality against $ds/s$ from $h$ to $1$ bounds the difference of the sums of $\log\max(h,s)$ over their respective spectra by $2\operatorname{rank}G\log(1/h)$. The log on the eliminated spectrum is its ordinary log.

Let $s_i=\sigma_i(D)$ and $q_i=\sigma_i(D(1))$ in common increasing order, counting all $12V$ spin, colour and site modes. The [translated-cell estimate](running_overlap_spectral_density.md) gives $(12V)^{-1}\sum_i(s_i-q_i)^2\le C_{A_0}\beta^{-1/3}$ throughout this shell. The same source's thermal free count gives $(12V)^{-1}\#\{q_i\le s\}\le C s^4$ for $0<s\le1$: the free gap is at least $c'/N$ and above it $(s+N^{-1})^4\le C's^4$. Integration gives $(12V)^{-1}\sum_i q_i^{-2}\le1+2C\int_0^1s\,ds$, and replacing free logs by their $h$-capped logs costs at most $12CV\int_0^h s^3ds$.

For every slot with $|s_i-q_i|\le q_i/2$, the two capped logarithms differ in absolute value by at most $2|s_i-q_i|/q_i$. Summing and applying Cauchy–Schwarz costs $C_{A_0}V\beta^{-1/6}$. On the other slots, either $q_i\le\beta^{-1/18}$ or $|s_i-q_i|>\beta^{-1/18}/2$. The free count and the squared-displacement estimate bound their total number by
$$
 C_{A_0}V(\beta^{-4/18}+\beta^{2/18-1/3})
   =C'_{A_0}V\beta^{-2/9}.
$$
Both capped logs lie between $\log h$ and zero, so these slots cost $C_{A_0}V\beta^{-2/9}\log(1/h)$. Taking one half of the log sum for the absolute Pfaffian, the total bound per site is
$$
 C_{A_0}\big[\beta^{-1/6}
       +(\beta^{-2/9}+\beta^{-1})\log(1/h)+h^4\big]
       \le C'_{A_0}\beta^{-1/6}.
$$
This proves (2) for the exact massless field, including every admitted index sector.

## Original gauge integration

Choose fixed $A_0$ large enough that the complementary pure-gauge probability is at most $e^{-c_0 V}$ with $c_0>12\log 2+1$, by the [original pressure tail](massless_relative_pressure.md). The shell has pure-gauge probability at least $1-e^{-c_0V}$. Equation (2) supplies both integral bounds there. On its complement $p_A/\det B\le1$, whereas the [free lower bound](free_anchor.md) gives $p_D(1)\ge2^{-12V}$. Thus the complementary upper contribution divided by $p_D(1)Z_1$ costs at most $e^{-V}$. This proves the first inequality of (3). Equation (1) and the [original vacuum lower estimate](massless_relative_pressure.md) $Z_0\ge p_D(1)Z_1\exp(-CV\beta^{-1/40})$ prove the second.

The true vacuum normalized by $Z_0$ is supported on $p_{BSB}>0$. There its expectation of $1/p_{BSB}$ is at most $\exp(CV\beta^{-1/40})$ by (1) and (3), since restricting the positive eliminated integral can only lower it. All original topological zero sectors enter (2) and both eliminated integrals. A cutoff-independent bound on the original top insertion in $Z_0$ units still requires its gauge average on the active chiral space.

Signed by OpenAI Codex, independent derivation `thermal_scope`.
