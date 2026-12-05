# Local retention of the physical singular band on all admitted gauge fields

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, C14. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (operator), OpenAI Codex (derivation). Use the original thermal half-overlap $D$ on $V=N^4$ sites, $N=32b$, $b=3^j$. The positive coupling $\beta$ obeys the running condition that $\beta/\log N$ lies in a fixed compact subinterval of $(0,\infty)$. The original terminal averages $Q_b$ and all massless source insertions are those of [exact blocking](uv20_exact_blocking.md). The independent [Neumann counting and sampling proof](block_local_soft_space_review.md) also treats smaller cells.

### A finite-range prescription for the subspace

Choose $L$ to be the greatest ternary power at most $\beta$, so $\beta/3<L\le\beta$, and take the spectral threshold $h=\beta^{-1/2}$. Eventually $L$ divides $b$. In the aligned tiling let $B_j$ be a core of side $L$, and enlarge it by one core on each side to side $3L$, with the original seam. Let $\phi_j$ be the positive part of $1-d(x,B_j)/L$, where $d$ is the periodic graph distance. It equals one on its core, vanishes off the enlargement, and its Lipschitz constant is $1/L$. At most $3^4$ enlarged boxes cover any site.

Let $D^{[n]}$ be the half-overlap with the [real Wilson sign series](local_charge_insertion.md) through order $n$. Since $1/2\le H^2\le49$ for the Hermitian Wilson operator $H$, the norm of its series tail in $D$ is at most $\epsilon_n=49(97/98)^{n+1}$. Choose the first $n\ge0$ with $\epsilon_n\le L^{-2}$. The polynomial reaches distance at most $2n+1$. Compute its paths in the original field, then take the principal compression of $\operatorname{Re}D^{[n]}+\epsilon_n1$ on the enlarged box, using $\operatorname{Re}M=(M+M^*)/2$. Before compression the form bounds are
$$
 D^*D\ \le\ \operatorname{Re}D^{[n]}+\epsilon_n1\
 \le\ D^*D+2\epsilon_n1 .
$$
They use the Ginsparg–Wilson normalization $\operatorname{Re}D=D^*D$. Let $E_j$ project onto local eigenvalues up to and including $h$. Restrict its range to the core by $R_j$ and adjoin the rows of the *actual* width-$L$ blocking average $Q_{L,j}$. The core projector $P_j$ is the support of $R_j E_j R_j^*+Q_{L,j}^*Q_{L,j}$ on that core. Set $P=\bigoplus_jP_j$, $F=1-P$. Support is the Borel limit of $M(M+\varepsilon)^{-1}$ for positive $M$ as $\varepsilon\downarrow0$. Covariance follows under each gauge frame change by conjugation. The sign polynomial has the original chiral Hermiticity and antiunitary symmetry. Its Hermitian part, scalar restrictions and transported row spaces preserve chirality and spin reality. Thus both projections preserve them. Each core needs only its enlarged box plus $2n+1$ path steps. The [original composition of averages](uv20_exact_blocking.md) gives $Q_bF=0$ exactly.

### Sampling every low singular vector

The restriction of $E_j\phi_j u$ belongs to the retained core for any fine vector $u$. By the spectral threshold, the preceding form bounds and zero extension,
$$
 h\|(1-P_j)R_j\phi_j u\|^2
 \le h\|(1-E_j)\phi_j u\|^2
 \le \|D(\phi_j u)\|^2+2\epsilon_n\|\phi_j u\|^2 .
$$
The sign-series range and geometric tail give a pointwise bound $C e^{-\mu d(x,y)}$ on the norm of the kernel of $D$ for fixed $C,\mu>0$. The vector of commutators $([D,\phi_j])_j$ has kernel norm at most $C' e^{-\mu d(x,y)}\min(1,d(x,y)/L)$ because only cutoffs at either endpoint contribute. Its scalar row and column sums are bounded by $C''/L$ by counting four-dimensional distance shells. The Schur norm test bounds its squared operator norm by $C''^2/L^2$. Using bounded overlap also for $\phi_j Du$ proves, on every admitted field,
$$
 \|Fu\|^2\le {C\over h}\left(\|Du\|^2+L^{-2}\|u\|^2\right).
 \tag{1}
$$
In particular, for $u=Fu$, $L^{-2}/h\to0$ gives $F D^*D F\ge ch$ on its range for a fixed $c>0$. If the singular values in a spectral subspace are at most $t$, its squared leakage into $F$ is bounded by $\eta=C(t^2+L^{-2})/h$. For the original Dirac Schur complement $S$ on the range of $P$, the [singular-frame argument](block_local_compensated_review.md) gives, in increasing order including multiplicity,
$$
 \sigma_i(D)\le\sigma_i(S)\le{\sigma_i(D)\over1-2\eta}
 \qquad(\sigma_i(D)\le t,\ 2\eta<1).
 \tag{2}
$$
For $t=M/N$ at fixed $M$, $\eta\le C_M\beta^{-3/2}$ eventually. Exactly zero singular values are included. The [oriented elimination proof](local_retained_schur.md) identifies both chiral kernels, proves the exact Ginsparg–Wilson relation for $S$, and gives the common strictly positive eliminated Pfaffian factor. The same factor multiplies the retained vacuum and every terminal Majorana word including the contacts, since the source rows annihilate $F$. In the formula for the top word the shift is $(bc_b)^{-1}Q_b^*Q_b|_P$ and the prefactor is the original $c_b^{r/2}$, $c_b=(1-b^{-1})/2$, $r=12\cdot32^4$. The inverse on $F$ decays exponentially in core distance with rate at least a fixed multiple of $h$ for large $N$. These are fixed-field identities, including at changes of retained rank.

### Dimension on the original action shell

Write $E=S_W/4$ for the sum of fundamental plaquette deficits, and $W$ for the bounded local curvature multiplier in the [overlap form comparison](plaquette_low_mode_count.md). That comparison gives $\Delta_U-W\le14D^*D$ and $\sum_{x\in\Lambda\ {\rm sites}}W(x)^2\le C E$, where $\Delta_U$ is the half-normalized covariant lattice Laplacian. Omitting the nonnegative crossing edges bounds the Neumann box form on vectors of $\operatorname{ran}E_j$ above by $14h$ after subtracting $W$. The reflecting heat bound and the positive heat integral split proved in the [independent review](block_local_soft_space_review.md) give
$$
 \operatorname{rank}E_j\le16 C_H
 \sum_{x\in 3B_j\ {\rm sites}}\big(W(x)+14h+(3L)^{-2}\big)^2,\qquad C_H<300 ,
$$
where $3B_j$ denotes the enlarged core. Each core adds at most twelve average rows. Summing with bounded overlap yields for fixed $A>2$
$$
 \operatorname{rank}P\le C(V/L^4+Vh^2+E)\le C_A V/\beta
 \qquad(\beta E\le A V).
 \tag{3}
$$
For sufficiently large fixed $A$ the omitted contribution of every fixed-degree terminal word, divided by the original vacuum $Z_0$, is bounded by $C_r e^{-2V}$ by the [gauge pressure comparison](massless_source_action_range.md). The bare gauge weight has the same upper-tail estimate in these units.

There are [nonempty open sets in this shell](physical_low_mode_multiplicity.md) with at least $V/(486\pi^2\beta)$ fine singular values below $4096(1023/1024)^{\lfloor N/(10^7\pi^2\beta)\rfloor}$. For any projector of smaller rank, its orthogonal complement intersects that low spectral subspace. A unit vector in the intersection has squared Dirac norm less than $ch$ eventually, violating the stated complementary form gap. This proves worst-case optimal order on the shell. Its probability is a separate question. The remaining C14 target is an integrated estimate in $Z_0$ units across that same shell. The independent [mass comparison](block_local_mass_comparison.md) gives it as a positive retained-space integral.

Signed by OpenAI Codex.
