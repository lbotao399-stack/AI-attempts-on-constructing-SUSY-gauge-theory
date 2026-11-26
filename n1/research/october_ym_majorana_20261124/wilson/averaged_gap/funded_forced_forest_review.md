# Forced spacetime forests with the funded terminal determinant

Use the original normalized fundamental $SU(2)$ Wilson action at fixed physical period, the sampled October transitions and the zero terminal fermion. Let $x_*>2$ solve $\log(x_*/2)=1-1/x_*$. Fix $0\le b_0<2/x_*$ and $m\ge-b_0/\beta$. Choose $b_0<u<2/x_*$ and $0<\theta<1$ such that $(1-\theta)u>b_0$. Write $d=u/\beta$ and $h'=((1-\theta)u-b_0)/\beta>0$. The [spacetime forest construction, (2)–(8)][forest] uses disjoint four-dimensional Neumann boxes whose sides belong to $[B,2B]$, $B=\lfloor c_*/\sqrt d\rfloor$ with sufficiently small fixed $c_*>0$. Write $v_i$ for the volume of box $i$, $P_i$ for its site projection, and $E_i$ for the event $\lambda_{\min}(W_i)\le d$ for its internal covariant Wilson half-Laplacian $W_i$.

### The forced positive law

In the full clamped precision $A$, keep the bare mass $m$ and add the site mass $dP_i$ on precisely the flagged boxes. Call the resulting precision $A_{\rm aux}$. To force box $i$, give it $dP_i$ whatever its flag. All other bonuses retain their original definition. The same estimate holds if any positive terminal penalty is omitted. Indeed $W\ge\bigoplus_i W_i$ since the crossing bonds have nonnegative energies. After setting aside $\theta W$, an unflagged unforced box has $(1-\theta)W_i+mI\ge h'I$; a flagged or forced box has $(1-\theta)W_i+(m+d)I\ge h'I$. Thus all these precisions have
$$
\operatorname{Re} A_{\rm aux}\ge\theta W+h'I
$$
through changes of the target's internal links and every interpolation that adds a positive penalty. Their oriented charge Pfaffians are positive by continuation in the common fine mass with flags fixed. Their compressed inverse bounds from the [cell estimate][cell] give, for a unit row supported on $s$ fine sites, a Hermitian inverse quadratic form bounded by $\min((h')^{-1}, C_\theta\sqrt s)$ at all sufficiently large cutoffs. In particular the inverse between two individual site fibers has norm bounded by $C_\theta$, by accretive factorization through its Hermitian half inverses.

### Conditional forest and return to the complete penalty

Fix all independent gauge-sampling variables and all fine links except the internal bonds of target box $i$. Delete both the terminal penalty and the terminal determinant on a deterministic set containing every terminal site whose coefficients can change with those bonds **and** every terminal site whose centered fine cell intersects the target. The second set has at most $C(1+B/L)^4$ sites for a cumulative factor $L$. By disjoint centered cells the remaining penalty has zero rows and columns on the target, even at its boundary. Its other entries and the remaining determinant factor are fixed over this fiber. [Local deletion][local] [Spatial support][cell]

In this forced, partially deleted weight, any site gauge rotation on the strict four-dimensional interior changes only unfrozen internal bonds. The unchanged penalty commutes with this rotation through its spatial support. The remaining fine precision transforms by gauge conjugacy, the other flags stay fixed, and the target bonus is the constant $d$ throughout. The charge orientation is preserved because fine adjoint rotations have determinant one. The conditional law is consequently invariant under the product of all strict-interior vertex rotations. For a deterministic forest there, choose one rotation at each root and solve along successive edges; this action is transitive on all raw $SU(2)$ edge assignments. The unique invariant probability is product Haar. This is the forest marginal after integrating out the other internal bonds. Transitivity would in general fail if the temporal bonds incident on the rotated vertices were frozen.

Vary a single internal bond with every other bond fixed. The log of the positive forced, partially deleted Pfaffian has derivative $\tfrac12\operatorname{tr}(A^{-1}\partial A)$, where $\partial A$ contains only bounded-rank Wilson hops between its two endpoints. The bound $C_\theta$ on these endpoint blocks makes the log Lipschitz constant uniform in the fiber, the depth and the volume. Thus the true conditional one-link density is exactly a Wilson staple with $0\le T\le6\beta$ times this positive uniformly log-Lipschitz factor. The [conditional staple bound (8)][forest] applies to every nonforest bond, with moment ceiling $3/(3+4\lambda)+o(1)$ at scale $\beta$ and fixed $\lambda>0$. Successively remove the nonforest factors before using the forest marginal. For any low box mode the sphere variational estimate in that proof gives upper exponential rate
$$
2\lambda u+\log8+3\log[3/(3+4\lambda)].
$$
Writing $x=1+4\lambda/3$, this rate is strictly negative for $u<2\log(x/2)/(x-1)$. Its maximal allowable $u$ is $2/x_*$. This supplies $\Pr_{\rm force,out}(E_i\mid\mathrm{exterior,seeds})\le e^{-c_u v_i}$ uniformly at the chosen strict margin.

Write $r_i$ for six times the number of removed final sites, and $\ell$ for the last factor. At fixed fine and sampled history, restoring the positive penalty increases the oriented Pfaffian. Indeed the inverse of the deleted accretive precision is accretive; the determinant lemma gives modulus at least one, and continuation fixes the sign. For the converse bound expand the removed Gaussian charge pairs. There are $r_i$ pairs with coefficient at most $\ell/L$ on unit rows supported in their respective terminal cells. The mixed-row Wick determinant bound for the deleted forced precision gives the uniform upper ratio $(1+C(\ell/L)\min(L^2,1/h'))^{r_i}$. Multiply by the determinant oscillation on these sites, at most $(1+3/(2\ell))^{r_i}$ at two or more steps and one at the first step. The constant lower endpoint of the determinant cancels from the conditional ratio.

The [funded support and factor estimates][cell] bound this full log loss by
$$
C v_i\frac{\log(2+L)}{L^4}+ C\log^3(2+\beta)=o(v_i)
$$
uniformly over all nonempty prefixes. The first product factor tends to infinity, every $L$ is at least that factor, and $v_i\ge c\beta^2$. The $J$ contribution uses $\ell/L\le1/\ell$ at two or more steps and $(J+4)^4\le C(1+\log^2\ell)$. At one step the direct overlapping-cell count applies. This proves the same conditional exponential rarity under the fully clamped forced measure.

On $E_i$ the forced and adaptive weights agree. On $E_i^c$ their comparison interpolates the local bonus from zero to $dP_i$ at a fixed field. The starting adaptive precision is accretive there; positivity and the above bound on each singleton inverse persist along the interpolation. Integrating $\tfrac12\operatorname{tr}(A_t^{-1}P_i)$ bounds the forced-to-adaptive Pfaffian ratio from above by $\exp(C_\theta d v_i)$, and monotonicity bounds it below by one. The contact determinant is common to the two weights. Therefore, after decreasing $c_u$ if necessary,
$$
\Pr_{\rm aux}(E_i\mid\mathrm{exterior,seeds})\le p_i,qquad
p_i=e^{-c_u v_i}.
$$
This is one conditional estimate in the same complete adaptive law for every target. All other flags are measurable in the exterior of $i$. The tower property implies that every intersection of flags on distinct boxes has probability at most the product of the corresponding $p_i$.

### Undoing the site masses and arbitrary fine sources

At each fixed history, expand the negative of the adaptive bonus in the Berezin integral. A flagged site contributes at most six charge pairs, with amplitude $d$ each. Every pair consists of two unit fine rows on that site. With the mixed Gram bound in the globally positive adaptive matrix these cost at most $C_\theta d$ each. Write $P_{\rm aux}$ and $P$ for the charge-normalized adaptive and original vacuum Pfaffians, respectively. For box $i$ set $y_i=(1+C_\theta d)^{6v_i}-1$. Dropping the empty insertion gives
$$
\left|P/P_{\rm aux}-1\right|
\le\prod_i(1+y_i\mathbf 1_{E_i})-1.
$$
With additional source rows the full expansion costs the product on the right before subtracting one, times the product of their row weights. These bounds require only division by the positive $P_{\rm aux}$. The common gauge density includes the full terminal determinant. Put $T=\sum_i p_i y_i$. By the factorial intersection bounds,
$$
\mathbb E_{\rm aux}\prod_i(1+y_i\mathbf1_{E_i})
\le\prod_i(1+p_i y_i)\le e^T,\qquad
T\le N^4\exp(-c\beta^2).
$$
Here $\log(1+y_i)\le C_\theta d v_i=o(v_i)$ and $\log N=O(\beta)$. The signed partition satisfies $Z/Z_{\rm aux}\ge2-e^T>0$. Consequently
$$
\Pr_{|P|}(P<0)\le\frac{e^T-1}{2-e^T},\qquad
\frac{\displaystyle\int F\,d\nu}{Z}
\le\frac{e^T}{2-e^T}
\prod_j\min((h')^{-1/2},C_\theta s_j^{1/4}).
$$
Here $d\nu$ is the common Wilson history/contact measure, and $F$ is the absolute mixed comass for unit fine source rows on fixed sets of $s_j$ fine sites. The free-row weight is $(h')^{-1/2}$. The result persists when the allowed rows depend measurably on the history within the fixed unit balls. It covers singular original Pfaffians by polynomial expansion. The same sitewise bilinear trace-norm disk as in the [local source proof][cell] follows with constants depending on $b_0,u,\theta$. The strict inequality $b_0<2/x_*$ refers to the bare Wilson mass on the recovered pure-gauge schedule.

[forest]: ../signed_window/spacetime_forest_orientation_gap.md
[cell]: funded_cell_source_bound.md
[local]: october_local_terminal_deletion.md
