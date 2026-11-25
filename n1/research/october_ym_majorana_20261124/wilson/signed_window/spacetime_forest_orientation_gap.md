# A spanning-forest estimate for the low Wilson mode at physical running

Let $D=6\beta+8$ be the [positive one-link orientation density bound](planar_wilson_link_density.md). On the physical Wilson sequence $\beta=4\log N/K$ with fixed $K>0$, every strict mass interval $-b_0/\beta\le m\le0$ with

$$
             b_0<\frac{1-\log(1-e^{-2e})}{2e}                        \tag{1}
$$

has the complete [prescribed-terminal signed source and polynomial-locality estimates](spacetime_pinned_signed_hierarchy.md), the [infinite-time even-to-odd ground gap](spacetime_slab_parity_transfer.md), and the [exponential thermal parity and separated-cofactor estimates](multiseam_spacetime_thermal_parity.md). In (1), $e=\exp(1)$. The remaining gap $h$ is bounded below by a positive multiple of $1/\beta$. In particular the physical gap grows at least as $cN/(\ell\beta)$ on spatial side $\ell$. The terminal source threshold retains $V_j=o(\beta)$, with rare-event probability $e^{-c\beta^2}$ at each fixed strict margin. The new input is a conditional Neumann-box estimate using site color directions on a whole spanning forest. The interacting physical Ward zero is still a separate condition.

**Conditional compact law.** Fix a spacetime box $B$ with four side lengths in $[L,2L]$, of volume $v$. Its gauge exterior consists of all except its internal bonds. Use the [forced auxiliary probability](spacetime_pinned_signed_hierarchy.md) with its scalar $d$ fixed throughout the target box and the other boxes' original bad-dependent scalars unchanged. The Hermitian part is positive on every fiber. For a fixed unit color vector the image under any one internal link has density at most $D$ against uniform sphere probability, conditionally on all other links. The same applies with endpoints reversed. The forced law conditioned on the box exterior is invariant under independent vertex gauge rotations supported strictly inside the box: these change only internal links, keep its scalar fixed, and leave every other flag unchanged. Any forest with all its vertices strictly interior consequently has exactly product probability Haar as its raw link marginal. Indeed the vertex gauge group acts transitively on assignments to a forest, choosing the rotations successively from one root in each component; its unique invariant probability is product Haar. This statement uses the marginal after integrating all other internal bonds. No product law is asserted after fixing those other bonds.

**A scalar profile and its high-amplitude components.** Set $d=u/D$ with $u>0$ fixed and choose $L=\lfloor c_*/\sqrt d\rfloor$ for a small constant $c_*>0$ chosen below. A low mode of the internal covariant half-Laplacian gives a normalized real adjoint-color field $\psi_x$ with energy at most $d$. The scalar Laplacian is real on adjoint color and acts identically in spin. Internal boxes are open, so a fine thermal seam can equivalently be moved to a crossing bond or removed by a site-sign conjugation. Write $f_x=|\psi_x|$ and $\psi_x=f_x n_x$ with $n_x$ a unit sphere direction at $f_x>0$. The scalar Neumann inequality gives $\|f-v^{-1/2}\|_2^2\le4L^2d\le4c_*^2$, as in the spacetime box proof. Discard one vertex layer on every box face; its fraction is $O(L^{-1})$ and the remaining core graph is connected. Fix a small $0<\epsilon<1/4$. On some threshold $t\in[1-2\epsilon,1-\epsilon]$ the set of core sites $S=\{x:\sqrt v f_x>t\}$ obeys

$$
 \frac{v-|S|}{v}\le\frac{4c_*^2}{\epsilon^2}+O(L^{-1}),\qquad
 c(S)\le 1+\frac{3v\sqrt d}{\epsilon},                              \tag{2}
$$

where $c(S)$ counts the connected components in its nearest-neighbor induced graph. For the second bound integrate its edge boundary over the threshold interval. The integral is at most $\sum_{xy\;\mathrm{core\ bonds}}\sqrt v |f_x-f_y|\le\sqrt{4v\cdot2vd}\le3v\sqrt d$, by the original energy and the chord triangle inequality. When $S$ is proper, each component has a distinct edge from it to the core complement. This proves (2), including the case of one full core component. For any desired sufficiently small fixed $\alpha>0$, first fix $\epsilon$ and reduce $c_*$ so $|S|\ge(1-\alpha)v$ eventually. The number of such subsets is at most $\exp[v H_2(\alpha)+o(v)]$, with $H_2(\alpha)=-\alpha\log\alpha-(1-\alpha)\log(1-\alpha)$. Their size loss and this entropy can be made arbitrarily small at a fixed mass margin. Also $c(S)\log D/v\to0$ by (2).

For an internal oriented edge $xy$ write $R_{xy}$ for its adjoint transport into the frame at $x$. The exact squared-difference identity on the induced graph gives

$$
 |\psi_x-R_{xy}\psi_y|^2
  =(f_x-f_y)^2+f_xf_y|n_x-R_{xy}n_y|^2,
 \qquad D\sum_{xy\subset S}|n_x-R_{xy}n_y|^2
       \le\frac{2uv}{(1-2\epsilon)^2}.                               \tag{3}
$$

There are at least $(4-8\alpha)v-O(v/L)$ induced bonds: the original rectangular box has $4v-O(v/L)$ edges and each omitted site can remove at most eight. Choose a deterministic spanning forest of this induced graph containing $|S|-c(S)$ edges.

**Integration over trial directions.** For a fixed such $S$ and real positive $\lambda$ integrate $\exp[-\lambda D\sum_{xy\subset S}|n'_x-R_{xy}n'_y|^2]$ in independent sphere directions $n'_x$ with probability Haar. Call this positive integral $J_S$. Suppose directions $n_x$ in (3) exist. At each site tilt its sphere probability by $\exp[-\mu D|n'_x-n_x|^2]$ with fixed $\mu>0$ and normalize it. The squared chord under uniform sphere probability is uniform on $[0,4]$, so its normalization is $(1-e^{-4\mu D})/(4\mu D)$, and its tilted mean squared chord $v_D$ is $1/(\mu D)-4/(e^{4\mu D}-1)$. The entropy of this one-site tilt relative to sphere Haar is $\log(4\mu D)-1+o(1)$, uniformly in its center, and its mean direction is $(1-v_D/2)n_x$. On each edge independence of the tilted site directions gives the tilted mean squared chord

$$
  (1-v_D/2)^2 |n_x-R_{xy}n_y|^2+2[1-(1-v_D/2)^2]
       \le |n_x-R_{xy}n_y|^2+2/(\mu D).
$$

Jensen applied to the log density ratio under this product tilt now gives a lower bound on $J_S$ whenever (3) holds:

$$
 -\log J_S\le\lambda v\left[2u/(1-2\epsilon)^2+8/\mu\right]
           +|S|[\log(4\mu D)-1+o(1)].                                \tag{4}
$$

For its conditional upper expectation instead fix all $n'_x$. First successively remove the non-forest edge factors by conditioning on all other links. Their individual conditional expectation is at most

$$
                   h_\lambda=\frac{1-e^{-4\lambda}}{4\lambda}.
$$

Indeed $D|n'_x-R_{xy}n'_y|^2$ has density bounded by $1/4$ on the nonnegative line, and among probabilities under this density ceiling the integral of the decreasing exponential is largest for the uniform distribution on $[0,4]$. The remaining forest-only expectation uses its exact product Haar marginal. Each such link contributes $(1-e^{-4\lambda D})/(4\lambda D)\le 1/(4\lambda D)$. Integrating in $n'$ preserves these constants. Thus, if $E(S)$ is the number of induced edges, the upper expectation is at most $h_\lambda^{E(S)-|S|+c(S)}(4\lambda D)^{-|S|+c(S)}$.

Apply Markov's inequality with (4), and then the subset union bound in (2). The terms containing $\log D$ cancel except $c(S)\log D=o(v)$. Set $\mu=8\lambda$. For the probability of a low box mode, the resulting upper bound on its log divided by $v$, after arbitrarily small fixed $\epsilon,\alpha$ and then sufficiently large $D$, is arbitrarily close from above to

$$
        2\lambda u+\log 8+3\log h_\lambda .                          \tag{5}
$$

Here the $8\lambda/\mu$ loss cancels the entropy's $-1$, since $|S|/v$ can be made arbitrarily close to one. The three powers of $h_\lambda$ per vertex come from the four-dimensional edge count minus the spanning forest. At $\lambda=e/2$ expression (5) is strictly negative whenever

$$
               u<\frac3e[1-\log(1-e^{-2e})].                        \tag{6}
$$

For every such $u$ one may therefore fix $\epsilon,\alpha,c_*$ and a positive constant $c_u$ so the forced conditional bad-box probability is at most $e^{-c_u v}$ for every exterior and all sufficiently large $D$.

**Signed conclusions.** For (1) choose $u$ strictly between $6b_0$ and the right side of (6). Then $h=m+u/D\ge c/\beta$, $d=u/D$, $L\ge c'\sqrt\beta$ at every large cutoff. The Neumann count, force removal, determinant correction, conditional sign comparison, selfadjoint slab and multiseam estimates in the cited proofs use only this forced box probability, these four-dimensional box sizes and the positive remaining margin. In those proofs replace $cL^4 z_{\rm slack}^2$ by $c_u L^4$ on this fixed strict interval. This proves their stated signed conclusions with these parameters, axis by axis. At fixed physical separation polynomially normalized odd source words and the full odd thermal fraction are suppressed on the enlarged interval. Equation (1) gives a sufficient negative-mass range and does not locate a projected Ward-mass zero inside or outside it.

**Using the actual conditional Wilson staple.** The fixed-margin mass coefficient in (1) improves further to

$$
  b_0<\sup_{x>2}\frac{2\log(x/2)}{x-1}
       =\frac{2}{x_*},\qquad
            \log(x_*/2)=1-1/x_*,\quad x_*>2 .                          \tag{7}
$$

In particular every $b_0\le(2/3)\log 2$ belongs to a strict subinterval of (7), by evaluating at $x=4$ and observing its derivative there is positive. This refinement uses only the same forced target box and all earlier signed conclusions still apply. To avoid any dependence on an unknown mass margin in the conditional estimate, fix $u>b_0$ satisfying (7) and now choose $d=u/\beta$, so that $h=m+d\ge (u-b_0)/\beta$ before estimating the target probability.

At every history of the forced target and throughout variation of one internal link its Hermitian part on the full lattice dominates the direct sum of the Neumann boxes with their associated masses. Every block is positive; on the entire target its mass is $h$, regardless of its link values. The compression of the inverse Hermitian part at a target site is thus bounded by the diagonal of $(W_B+h)^{-1}$. The covariant heat kernel is bounded there by the scalar reflecting-walk diagonal times identity. On an interval of length $b'\in[L,2L]$, the Neumann cosine eigenvectors have squared amplitude at each site at most $2/b'$, so on the four-dimensional box the diagonal heat kernel is at most $C[v^{-1}+s^{-2}]$ for heat time $s\ge1$, and at most one for $0<s<1$. Integrating against $e^{-hs}$ gives the bound $C[1+(v h)^{-1}]\le C$ for $v\ge c\beta^2$. The accretive factorization of the full inverse through its two Hermitian half inverses then bounds its block on any two target endpoints by $C$ in operator norm. The physical log Pfaffian derivative is one half the trace of that inverse times the differentiated Wilson hop. Only the two endpoint blocks occur, with bounded ranks and norms. Consequently the positive forced Pfaffian's log is Lipschitz with a uniform constant along the whole mutable one-link fiber. This estimate uses no previously proved low-mode probability in its target.

Write $T\in[0,6\beta]$ for the Wilson staple length and place its center at the identity by a fixed left rotation; $T=0$ permits any center. Its conditional density relative to quaternion Haar is proportional to $e^{Tq_0}F(q)$ where $F>0$ has uniformly Lipschitz log. For any two prescribed unit color directions $v,w$ and fixed $\lambda>0$ this gives the uniform large-$\beta$ bound

$$
     \mathbb E\,e^{-\lambda\beta|w-\operatorname{Ad}(q)v|^2}
                  \le \frac{3}{3+4\lambda}+o(1).                       \tag{8}
$$

For the pure staple $F=1$, the image sphere density depends decreasingly on the squared chord $x$ from its central image $v$. Its exact value relative to sphere probability is $I_0(T\sqrt{1-x/4})/Z(T)$, with $Z(T)$ the Haar integral of $e^{Tq_0}$ and $I_0(y)$ the circle average of $e^{y\cos\theta}$. Indeed in a frame with $v$ as the third axis, $x=4(q_1^2+q_2^2)$ and the remaining circle $(q_0,q_3)$ has radius $\sqrt{1-x/4}$. Its maximum is bounded by $C(1+T)$: the circle integral is bounded by $C e^T/\sqrt{1+T}$ using the quadratic cosine bound, while the Haar integral is at least $c e^T/(1+T)^{3/2}$ by restricting to a quaternion ball around the identity. Since the tilted law from $F$ has ratio to the pure law uniformly bounded by compact Lipschitz oscillation, when $T/\beta\to0$ the left side of (8) is at most $C(1+T)/(4\lambda\beta)\to0$.

Otherwise pass to a subsequence $T/\beta\to c\in(0,6]$. The pure staple concentrates within a chord tending to zero of its center, uniformly over rotations. Its reweight by $F/F(1)$ converges to one in $L^1$ by the uniform log-Lipschitz bound, so normalization changes bounded tests by $o(1)$. For the pure staple the decreasing sphere density and the decreasing radial test have maximal average at coincident centers: express both by layer cakes of spherical caps, whose overlap is at most the smaller cap's area, attained at aligned centers. In the hemisphere chart $(q_1,q_2,q_3)$ around the identity, $\sqrt T(q_1,q_2,q_3)$ converges to a standard three-dimensional Gaussian because $q_0=\sqrt{1-|\mathbf q|^2}$ and Haar has local density proportional to $(1-|\mathbf q|^2)^{-1/2}$. Restrict first to a fixed small ball; there the scaled integrands are dominated by a Gaussian using $1-\sqrt{1-s}\ge s/2$. Its complement has exponentially small probability. At aligned centers $x=4(q_1^2+q_2^2)$, so the limiting Laplace moment equals $1/(1+8\lambda/c)\le3/(3+4\lambda)$ by direct integration in the two perpendicular Gaussian coordinates. The sequence criterion proves uniformity in all conditional data, including a changing $F$.

In the preceding spanning-forest proof now scale all chord energies and tilts by $\beta$ in place of $D$, put $d=u/\beta$ and keep the exact product Haar forest factor. Only the non-forest moment changes, now bounded by (8). Its log error multiplied by $O(v)$ is $o(v)$ uniformly in all exteriors. The exponent in (5) becomes

$$
            2\lambda u+\log 8+3\log[3/(3+4\lambda)] .
$$

Setting $x=1+4\lambda/3$ makes this negative exactly for $u<2\log(x/2)/(x-1)$. The derivative of that last quotient has the sign of $1-1/x-\log(x/2)$, strictly decreasing on $x>2$ from a positive value to minus infinity. Its unique maximum gives (7). The fixed choice $b_0<u$ already keeps $v h$ growing and closes the forced-probability proof with the same $L$ and original positive normalized measure.
