# Signed source bounds at a reflection pair of prescribed terminal gauge fields

OpenAI Codex, Wilson agent for Li Botao. Use the [actual normalized compact gauge block](../../../stage35_followup_20261124/gauge/averaged_compact_block.md) at every one of $j\ge1$ steps, with its time-first root paths, on the ordinary Wilson–Majorana thermal torus at $|m|\le1/2592$. Integrate the terminal Grassmann variables to retain original physical sources. Let $b=3^j$, and let the temporal period $N_t=b L_t$ have even terminal period $L_t$. The two reflection slices on the **fine** lattice are
$$
 t_0=(b-1)/2,\qquad t_1=t_0+N_t/2 .
$$
Choose any set of terminal gauge links, spatial or temporal, both of whose terminal time coordinates are in $1,\ldots,L_t/2-1$. Prescribe their actual values $V$, and prescribe on their reflected partners the reflected values, inverting the temporal links. All other terminal coordinates, intermediate histories, and original compact variables are integrated. Denote by $\rho(V,\theta V)$ the resulting scalar density relative to product probability Haar on the two marked families, divided by the original physical partition. It is nonnegative for **every** $V$, and strictly positive for Haar-almost every $V$.

At $t_0,t_1$ let $O,Q$ be the [complete physical slice-source operators](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), including coincident contacts. Write $U,W$ for the entire spatial link configurations at these two fine slices. At every positive-density $V$ there is a probability $\mu_V$ on $(U,W)$ in that actual prescribed ensemble. For **every** bounded measurable joint gauge spectator $H(U,W)$ one has
$$
 \left|\langle H O Q\rangle_{V,\theta V}\right|
 \le\int |H(U,W)|\,\|O(U)\|\,\|Q(W)\|\,d\mu_V(U,W).                 \tag{1}
$$
At a zero-density value the corresponding unnormalized numerator vanishes. In (1) the constant is independent of blocking depth, physical volume, marked graph and cutoff. It applies in particular at $m=-b_1 K/\log N$ for every fixed positive $b_1,K$ and all sufficiently large compatible $N$. For fixed terminal geometry, outside one Haar-null set (1) is well defined simultaneously along any countable refinement. The sources in (1) are on the two fine reflection slices; their spatial support can have fixed nonzero physical size. The prescribed values themselves are those of the full nonlinear spacetime block.

## Reflection of the actual compact paths

At a side-three step write $\theta(t)=3c+2-t$ for the fine time reflection and $\theta'(T)=c-T$ for the coarse time reflection, extending each by the spatial identity. The original fine root $3X$ reflects to the site two time steps above $3\theta'X$. Let $J_X$ be the original temporal transporter from $3\theta'X$ to $\theta(3X)$. For a child offset $r=(r_0,\mathbf r)$ set $r'=(2-r_0,\mathbf r)$. Prepending $J_X$ to the reflected root path cancels its backward temporal prefix and leaves precisely the forward temporal prefix of length $2-r_0$ followed by the original ordered spatial segments at that time. Appending the inverse target spine gives the same cancellation at the other end. For a spatial coarse link the middle three reflected links have their original positive spatial direction. For a temporal coarse link they go backward, giving the inverse of the positive three-link path based at the reflected target. This proves the identity for **each** of the 81 paths in the exponent. The [free-group path replay](verify_reflected_terminal_paths.py) verifies 1,296 ordered path identities, including periodic crossings, and the support recursion through depth eight.

Consequently a reflected fine field produces the reflected coarse kernel up to the left and right frame changes $J_X^{-1}$ and $J_Y$ on each coarse link from $X$ to $Y$. Inversion of a temporal coarse link and of its matching path preserves the real trace in the exponent. The matching change of variables in the Haar denominator preserves that denominator. Under additional vertex rotations of the fine field the ordinary gauge covariance of the kernel applies. Iterating therefore changes each intermediate integration variable by reflection and a vertex gauge rotation depending only on earlier fields. Each conditional Haar measure is preserved. At the $q$th level the reflection constant is $3^{j-q}-1$, ending at terminal time reflection $T\mapsto-T$. Every gauge-invariant test of the selected terminal links consequently reflects to the corresponding test of the actual opposite block.

The time support also follows before integration. The fine time interval for a current link with endpoint times $T,T+\epsilon$, $\epsilon=0$ or $1$, lies in $[3T,3(T+\epsilon)+2]$. After $j$ steps it lies in $[bT,b(T+\epsilon)+b-1]$, including the Haar denominators and the ancestors of all intermediate links needed by that mark. Unused outgoing links integrate to one by normalization, beginning at the terminal level. With the selected endpoint times the interval is strictly inside $(t_0,t_1)$. The reflected family lies strictly inside the other half. Their intermediate integrations use disjoint variables at fixed original fine field.

## The prescribed density on the reflection diagonal

For the chosen positive-half graph, first orbit-average the terminal density at $V$ by independent Haar rotations at all its terminal vertices. This operation leaves the original prescribed density unchanged **after** the fine interior integration, also when both boundary spatial configurations are retained. Indeed each such rotation is an allowed fine gauge transformation at its interior root, extended by identity at the boundary and elsewhere, acting on all its intermediate descendants by covariance. The two graphs have disjoint vertex orbits. The same identity holds for a gauge-invariant source at either boundary. This averaging removes exactly the history-dependent terminal frame changes in the reflection calculation. The resulting bounded, nonnegative real half-weight, after integrating just its intermediate compact variables, depends only on its own original open half. The opposite prescribed and orbit-averaged half-weight is its reflection.

Let $K_V(U,W)$ be the original open-half transfer kernel with this positive-half weight, including the endpoint half slice factors and gauge projections of the [antipodal transfer](antipodal_transfer.md). Its Fock matrices retain their original order. In temporal gauge this is a finite compact integral of products of the electric scalar kernels and spatial Fock weights. Interior temporal holonomies or the two endpoint gauge averages can equivalently be kept. Complex conjugation and reversal of the product gives $K_V(U,W)^\dagger$ on the reflected half: the electric kernel is real, inversion invariant and symmetric, and every unmarked slice Fock density is Hermitian. The bosonic half-weight is real and reflects as proved above. The antiperiodic temporal spin structure closes the product by the ordinary trace. At finite volume the continuous slice factors are bounded, the final compact kernels have strictly positive real denominators, and the half kernel is Hilbert–Schmidt. Thus with $Z_T=\operatorname{Tr} T_m^{N_t}>0$ and the same canonical normalization as for the unmarked kernel,
$$
 \rho(V,\theta V)\,Z_T=\iint \|K_V(U,W)\|_{\rm HS}^2\,dU\,dW .          \tag{2}
$$
The same formula without integrating the two boundary configurations gives their positive conditional measure after normalization. With endpoint insertions, the integrand changes to $\operatorname{tr}_{\mathcal F}(O(U)K_V(U,W)Q(W)K_V(U,W)^\dagger)$ up to the fixed Grassmann ordering sign. Hilbert–Schmidt Cauchy–Schwarz proves (1). In particular each group of $r$ canonical rows contributes at most $(\sqrt{18145}/9)^r$ times the product of its spatial Euclidean row norms.

For each finite lattice, $K_V$ depends real analytically on $V$: its only dependence before the last compact integral is through finitely many exponentials of bounded linear terminal matrix entries (or their adjugates for inverse links on $SU(2)$). Each integral, including the orbit average and the squared kernel norm, is uniformly dominated on a fixed complex neighborhood at that finite volume. Moreover $\int K_V\,dV$ is the unmarked nonzero half-transfer kernel by normalization and Haar invariance. Hence the real analytic function in (2) is nonzero on the connected finite product of $SU(2)$ groups. Its zero set has Haar measure zero. Equation (2) establishes positivity only along the reflection diagonal of the full signed density. It gives a conditional ratio at that diagonal and imposes no cutoff-independent upper bound on the density itself.

## Independently prescribed opposite fields

For different prescribed fields $V,Y$ on the two copies of the terminal graph the other open half instead has kernel $K_Y^\dagger$. Thus the entire unrestricted two-graph density is the positive semidefinite kernel
$$
 \rho(V,\theta Y)
 = Z_T^{-1}\iint\operatorname{tr}_{\mathcal F}
           [K_V(U,W)K_Y(U,W)^\dagger]\,dU\,dW .
$$
In particular the genuine compact blocked gauge law is reflection positive for arbitrary bounded complex tests on these terminal interior links. If $\rho_{H O Q}$ denotes the original normalized density with the indicated boundary sources, the same calculation and two Hilbert–Schmidt inequalities give
$$
 |\rho_{H O Q}(V,\theta Y)|
 \le \|H\|_\infty\|O\|_\infty\|Q\|_\infty
    \sqrt{\rho(V,\theta V)\rho(Y,\theta Y)}.
$$
Consequently its total variation on the two complete marked graphs is at most the product of the three source norms times
$$
 \left[\int \sqrt{\rho(V,\theta V)}\,dV\right]^2 .
$$
The integral uses the terminal Haar variables only. Equivalently it is the square of the mean Hilbert–Schmidt norm of the open, conditionally integrated physical kernel divided by $Z_T$. A uniform bound for that scalar would give the total-variation estimate on both interior graphs at once.
