# Weight of nearly flat exteriors in the unrestricted massless source integral

Issue #305, C14. Li Botao, operator. OpenAI Codex, proof. Use the original thermal lattice with $V=N^4$ sites and $4V$ stored fundamental gauge links. Let $Z_0$ be the unrestricted massless vacuum integral and $T_b$ the complete terminal top density. Suppose $\beta/\log N$ stays in a fixed compact positive interval. For a fixed $a\ge1$ and any integers $0\le M=o(V)$, let $\mathcal U_{N,M}$ be the fields that, after a site gauge change, agree to operator-norm chord $N^{-a}$ with the [flat thermal resonance](resonant_sparse_links.md) on all but at most $M$ links. Allow any positions and any admitted values on the exceptional links. Then
$$
 \lim_{N\to\infty}
 \frac{1}{V\log N}
 \log\left[\frac{1}{Z_0}\int_{\mathcal U_{N,M}}T_b\,d\mu_\beta\right]
 =-9a .                                                             \tag{1}
$$
The sector, Haar and plaquette restrictions are exactly those of the original gauge measure. This is an absolute estimate in unrestricted vacuum units, including all the frozen exterior coordinates of the one-link experiment.

### How many links can be aligned with a flat connection?

For $0<h<1/4$, write $H_N(U,h)$ for the greatest number of stored links of $U$ that can be brought within chord $h$ of **any one flat field** by a site gauge change. A tree can always be brought to the identity, hence $H_N\ge V-1$. For integers $0\le l\le3V$ we have
$$
 \frac{1}{Z_0}\int_{\{H_N\ge V+l\}}T_b\,d\mu_\beta
 \le e^{C V}\,\beta^{9V/2}\,h^{3l-4}.                              \tag{2}
$$
The same upper bound holds for the original vacuum integrand.

To prove it, trivialize a flat periodic field along paths on the universal cover. Its four fundamental period holonomies commute by the vanishing of the elementary plaquettes. Commuting $SU(2)$ matrices are simultaneously unitarily diagonalizable, also when they are central. Equivalently, in a fundamental cube all interior links can be put at the identity, and the links across the four seams at their respective constant diagonal holonomies. The four angles have a joint chord-$h$ net of size at most $C h^{-4}$. For each of the $V$ site gauges take an $h$-net of $SU(2)$ of cardinality at most $Ch^{-3}$, by disjoint half-radius Haar balls. Changing both endpoint gauges and the reference by these amounts costs at most $3h$ in each link chord. For any prescribed subset of $V+l$ links, product Haar assigns the enlarged balls on those links mass at most $(C h^3)^{V+l}$; enlarge $C$ to cover radii up to $4h$. Taking the union over at most $2^{4V}$ subsets and both nets yields the Haar bound $e^{CV}h^{3l-4}$. One has $T_b,p\le1$, the gauge density is at most $W_\beta(1)^{6V}$, and $Z_0/W_\beta(1)^{6V}\ge e^{-CV}\beta^{-9V/2}$ by the [original vacuum pressure estimate](typical_patch_covering.md). This proves (2).

At $h=1/N$, for every fixed $\kappa>0$ the right side of (2) is at most $e^{-\kappa V}$ whenever
$$
 l\ge \frac{3 V\log\beta}{2\log N}
          +\frac{C_\kappa V}{\log N}+2
$$
with a sufficiently large $C_\kappa$. The normalized top measure satisfies the same conclusion up to the fixed reciprocal of its lower partition ratio $c_b^{r/2}$. Thus $H_N/(4V)$ tends in probability to $1/4$ under both the actual vacuum and the complete terminal-source laws. This count maximizes over gauges, flat holonomies and subsets simultaneously.

### Matching lower bound at the specified resonance

At the resonant field $U_0$, the [lifted determinant calculation](resonant_sparse_links.md) gives $T_*\ge c p_\#$ and $\|L_*^{-1}\|\le C N$. For the inverse insert $B$ on both sides of the uniformly bounded inverse of $B L_* B$, using $\|B\|^2\le CN$. The [flat determinant comparison](thermal_flat_determinants.md), after omitting just the two resonant momenta, bounds $p_\#$ below by a fixed multiple of the identity-link vacuum. The [free thermal determinant](free_anchor.md) bounds the latter below by $2^{-12V}$.

Take fundamental link chord at most $c N^{-a}$ from $U_0$ on every link in one gauge, for fixed sufficiently small $c>0$. The Wilson stencil and the uniform sign-contour gap give $\|D-D_0\|\le Cc/N$ using the maximum link change. Each averaging path has at most $4b$ steps and each disjoint block has normalized row weights. Thus $t\|P-P_0\|\le Cc/N$. Consequently $\|L_*^{-1}(L-L_*)\|\le1/2$, and all singular values of the determinant ratio matrix are at least $1/2$. Taking its determinant square root proves $T_b\ge 2^{-6V}T_*\ge e^{-CV}$. Every face chord is at most $4c/N$; positivity of the collar near identity and the Wilson action bound give gauge density at least $e^{-CV}W_\beta(1)^{6V}$ there. These inequalities are gauge invariant.

The union of the site gauge translates of this product ball has Haar volume at least $(c' N^{-3a})^{3V+1}$. Indeed put both the field and the reference in a based spanning-tree frame. In product Haar measure the $3V+1$ independent off-tree transports have product Haar law conditional on the tree frames. Restrict each to the indicated ball around its reference value in that frame. Undo the reference gauge to obtain the required representative. [Tree-frame measure](tree_patch_source_coverage.md)

This subset is contained in $\mathcal U_{N,M}$ even at $M=0$. Since $Z_0\le W_\beta(1)^{6V}$, its contribution gives the lower logarithmic rate $-9a$. For the upper bound in (1) put $l=3V-M$ and $h=N^{-a}$ in (2), which even allows the flat reference to vary. Since $M/V\to0$ and $\log\beta/\log N\to0$, the upper rate is also $-9a$. In particular the conditional $N^{12}\beta^2$ enhancement can coexist with a vanishing absolute contribution from the entire gauge-saturated family for every subextensive choice of exceptional links. The contribution to C14 of exteriors outside these nearly flat families remains open.

[Independent review](resonant_exterior_weight_review.md).

Signed by OpenAI Codex.
