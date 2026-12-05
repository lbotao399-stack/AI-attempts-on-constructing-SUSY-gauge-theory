# Which fine modes can make a normalized physical source unbounded?

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. On $N=32b$, $b=3^j\ge3$, let $Q_b$ be the actual parallel-transported terminal block average of rank $r=12\cdot32^4$. Let $\Pi$ be the spectral projection of the full massless $|D|=(D^*D)^{1/2}$ onto $[0,1/b]$. For any $1\le v\le b^4$, the following fields together contribute at most $7^{r/2}$ to $Z_{\rm top}/Z_0$:
$$
 \|Q_b\Pi\|^2\le v/b^4,
 \qquad \sigma_{\min}(D)\ge v/b^5 .                                 \tag{1}
$$
The bound holds under the original gauge integral at every coupling. Keeping only the first condition, including **exact kernels**, bounds this contribution by $7^{r/2} Z_{v/b^5}/Z_0$, with the ordinary full massive vacuum at the indicated bare mass. Thus the cost of a band weakly visible in the terminal average can be tested at a mass smaller than the physical mass $1/b$ by a factor $v/b^4$.

## Complementary determinant estimate

At one field let $F_U(x_b)$ be the undivided conditional [source polynomial](terminal_quadratic_response.md) at $x_b=2/(b+1)$, before multiplication by the original gauge weight. With $t=x_b/(1-x_b)=2/(b-1)$ and $P=Q_b^*Q_b$, it equals $(1-x_b)^{r/2}|\det(D+tP)|^{1/2}$. The original full terminal density satisfies $T_b=[(1+b^{-1})/2]^{r/2}F_U(x_b)\le F_U(x_b)$. Let $D_m=m+(1-m)D$ and $p_m=|\det D_m|^{1/2}$. For $0<m\le1$,
$$
 T_b\le p_m\left[1+t\|Q_b|D_m|^{-1}Q_b^*\|\right]^{r/2}.           \tag{2}
$$
In fact the [Ginsparg–Wilson mass relation](spectral_mass.md) gives $|D_m|^2=m^2+(1-m^2)|D|^2$. Since the overlap singular values lie in $[0,1]$, $|D_m|\ge|D|$ and $|D_m|\ge m$. Conjugating $D+tP$ on both sides by $|D_m|^{-1/2}$ divides its absolute determinant by $|\det D_m|$. Its first term $D|D_m|^{-1}$ is a contraction by normality. The second is positive of rank at most $r$ with norm exactly $t\|Q_b|D_m|^{-1}Q_b^*\|$. By the singular-value min–max principle all but at most $r$ singular values of the sum are at most one, as one may restrict the domain to the kernel of the second term. The other singular values are bounded by the sum of the norms. Taking their product and the square root proves (2). This proof also works at $m=0$ wherever $D$ is invertible.

Above $1/b$, the norm of $|D_m|^{-1}$ is bounded by $b$. On the complementary band its compression costs at most $\|Q_b\Pi\|^2/m$, using that $Q_b$ is a coisometry. With $m=v/b^5$ and the first condition in (1) this cost is at most $b$. Since $t\le3/b$, (2) gives $T_b\le7^{r/2}p_m$. If both conditions (1) hold, the identical calculation at $m=0$ replaces the inverse mass by the reciprocal smallest singular value. Integration gives the two stated bounds. The estimates require no division by a vanishing conditional vacuum.

## Spatial meaning and the failure test

For an arbitrary fine site subset let $\chi$ multiply by its indicator on all spin and color coordinates, and let $n_B$ count its sites in terminal block $B$. The [actual block weights](fixed_resolution_saturation.md) are $b^{-2}$ times isometries at the individual sites, with disjoint blocks. Hence $Q_b\chi Q_b^*$ is exactly block diagonal with blocks $n_B b^{-4}1$ for all gauge fields. Submultiplicativity gives
$$
 \|Q_b\Pi\|\le b^{-2}\sqrt{\max_B n_B}+\|(1-\chi)\Pi\|.
$$
The site mask can depend on the field. A band supported on at most $v$ sites per block satisfies the first condition in (1); for approximate support the displayed inequality gives the actual price. The norm measures the entire low subspace, including coherent combinations of individual modes.

Suppose $Z_{\rm top}/Z_0$ diverges along a subsequence of the running law. For every sequence $1\le v\le b^4$ the top probability of the two good conditions together is at most $7^{r/2}Z_0/Z_{\rm top}$ and therefore tends to zero. With probability tending to one under that same top law one must then find
$$
 \sigma_{\min}(D)<v/b^5
 \quad\text{or}\quad
 \|Q_b\Pi\|^2>v/b^4 .                                                  \tag{3}
$$
If in addition $Z_{v/b^5}/Z_0$ stays bounded, the second event alone has top probability tending to one. In that case the entire weakly visible contribution, including detected exact zero modes, is bounded in original vacuum units. For $v=o(b^2)$ the auxiliary mass comparison pays a vanishing log price above the physical band: on every field the product of massive factors there divided by their massless product is between one and $\exp(3N^4m^2b^2)$, by the mass relation and $\log(1+y)\le y$. Its upper logarithm is $3\cdot32^4v^2/b^4$. Thus passing to a mass only below the physical cutoff in this auxiliary test costs a factor tending to one, also after integration. The two resulting mass integrals are positive for $m>0$.

On the running family the [integrated rank estimate](integrated_subsupport_rank.md) allows the event (3) to be intersected with its retained count bound at $N^{-\alpha}$, $0<\alpha<1$, with lost full top weight at most $\exp(-\kappa V\beta^{-1/40})$ in original vacuum units. For large $N$, $1/b<N^{-\alpha}$. The probability of the remaining alternative in (3) and the unnormalized mass ratio at $v/b^5$ have no cutoff-independent upper estimate here. These statements bound the actual contributions satisfying the displayed conditions; no localization hypothesis is imposed on the original measure.

Signed by OpenAI Codex.
