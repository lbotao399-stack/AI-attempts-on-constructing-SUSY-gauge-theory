# The one-loop Wilson mass coefficient in a nonperturbative singular-count bound

On the physical thermal Wilson regulator let $\beta=4\log N/K$, $K>0$, $V=N^4$, and let the real sea mass tend to zero. In the original [on-shell calculation](../mass_root/taniguchi_mass.md), $W(k)=\sum_{i\;\mathrm{axes}}(1-\cos k_i)$ and $D(k)=W(k)^2+\sum_{i\;\mathrm{axes}}\sin^2 k_i$. Put

$$
 b_{\rm pole}=8\int_{[-\pi,\pi]^4}
              \left[\frac1{2W(k)}+\frac2{D(k)}\right]
                  \frac{d^4 k}{(2\pi)^4}=-\beta m_{\rm pole}^{(1)} .   \tag{1}
$$

Fix $0<b<b_{\rm pole}$. For **every** real valence mass $m\to0$ and singular threshold $h\ge0$ with $h-m\le b/\beta$, the full number of singular values of the original $D_m$ at most $h$ satisfies

$$
 \frac{\beta^2}{V}\,\mathbb E_{F_j}
           \operatorname{Tr}\mathbf1_{[0,h]}(|D_m|)\longrightarrow0. \tag{2}
$$

Here $F_j$ is the undivided source comass of the original sea at degree $2j$, $j=o(V)$, including the absolute Pfaffian at $j=0$. For each $a>0$ the unnormalized $F_j$ weight of a count at least $a V/\beta^2$, divided by the actual **signed** sea vacuum, is at most $e^{-c_a V}$ for large $N$. The conclusion permits individual localized singular pairs below this coefficient. The bound identifies the perturbative coefficient as a one-sided nonperturbative threshold for multiplicity; it does not determine the interacting Ward mass.

**A positive form sensitive to the Dirac equation.** For fixed $\lambda>0$ use $W+\lambda D_0^*D_0$ on the actual lattice, where $W$ is the covariant half-Laplacian and $D_0$ is the mass-zero Wilson operator. In each cube of $l^4$ vertices keep the internal bonds of $W$ and only the rows of $D_0$ at vertices with all eight neighbors in the cube. Summing these box forms gives a lower bound on the full form because all omitted squares are nonnegative. The flat box has the twelve constant spin-color rows as its nullspace, with a positive gap on their complement at each fixed $l$ from the Neumann term alone.

Choose a flat tree frame in the box. The [fixed-box Maxwell law](critical_mass_maxwell_neumann_edge.md) gives first-order adjoint bond variations $K_e=2A_e\times$ at scale $\beta^{-1/2}$, with an unimportant common orientation sign. Here the three real colors of the complexified stationary transverse potential $A$ are independent, its Fourier covariance on the bond directions is the gradient-transverse projector divided by $2W(k)$, and the real-space potential is real. A tree lift and the restricted transverse lift differ by a gradient; changing lifts is absorbed into the vertex correction below. For a constant complex spin-color vector $v$ and a vertex correction $\xi$ let $s=d\xi+K v$ on internal edges, where $(d\xi)_i(x)=\xi(x+\hat i)-\xi(x)$. On an interior vertex put

$$
 (L s)(x)=\sum_{i\;\mathrm{axes}}
     [-P_i^- s_i(x)+P_i^+s_i(x-\hat i)],\qquad
                   P_i^\pm=(I\pm\gamma_i)/2 .                       \tag{3}
$$

Expanding the two oriented Wilson hops shows that $(L s)(x)$ is the first variation of $D_0(v+\xi/\sqrt\beta)$ multiplied by $\sqrt\beta$. In particular $Ld$ is the flat Wilson matrix with symbol $\widehat D_0=W+i\sum_i\gamma_i\sin k_i$. The limiting scaled box eigenvalues are exactly the twelve eigenvalues of the Hermitian form

$$
 \frac1{l^4}\min_{\xi}
          \left(\tfrac12\|d\xi+K v\|_{\rm edges}^2
                   +\lambda\|L(d\xi+K v)\|_{\rm interior}^2\right). \tag{4}
$$

Indeed on bounded charts of the fixed rescaled plaquette variables with positive real plaquette parts, the constant block starts at second order and the off-diagonal block at first order. Three colors and four spins give twelve $O(\beta^{-1})$ eigenvalues by constant trials. Inverting the complementary flat-gapped block gives the least-squares form (4) by its Schur complement at this order. Changing the complementary inverse from zero spectral parameter to an $O(\beta^{-1})$ parameter changes this Schur form only at order $O_l(\beta^{-2})$ on a bounded chart. The finite Taylor estimates and tightness thus give the joint limiting ordered eigenvalues at fixed $l$ as in the Neumann calculation.

**Increasing the box with both terms present.** Work first in the full stationary Maxwell field and fix $v,\lambda$. In the space of square-integrable stationary edge arrays, with norm per vertex, minimize $\|s\|^2/2+\lambda\|Ls\|^2$ over $s=K v+w$ with $w$ in the closure of stationary gradients. In Fourier variables $w$ ranges in the longitudinal direction times an arbitrary spin-color vector, separately at each nonzero momentum. This follows by cutting off $|e^{ik}-1|<\epsilon$ and taking an ordinary stationary potential for every such truncated longitudinal array. The strictly positive quadratic form gives a unique minimizing correction $w$, which is a linear translation-invariant multiplier of the Gaussian input; equivalently minimize the finite-dimensional quadratic at each momentum. Write $s_*=K v+w$ at that minimum. The stationary edge flux

$$
                 J=s_*/2+L^*(\lambda Ls_*)
$$

is orthogonal to gradients, hence $d^*J=0$ in Fourier space. Its coefficients and those of $s_*,\lambda Ls_*$ have finite variance, since the zero correction has finite energy and $L$ is bounded. All have absolutely continuous covariance spectra, as Fourier multipliers of the given Gaussian with finite output variance. Their box-averaged quadratic pairings converge in mean to their stationary expectations by Fourier decay and Wick's identity.

For the upper bound in (4), truncate $w$ away from the momentum ball of radius $\epsilon$ about zero and use its square-integrable vertex potential restricted to the cube. Its gradient equals the restricted trial gradient on every internal edge, and the interior $L$ rows equal their infinite expressions. The variance of the omitted low part tends to zero with $\epsilon$, and only a vanishing proportion of rows is lost at fixed $\epsilon$ as $l\to\infty$.

For the matching lower bound, truncate the stationary flux $J$ away from the same ball. It is the backward divergence of a stationary square-integrable two-cochain there: apply the lattice curl and divide by $2W(k)$ on the transverse space. Retain just its internal plaquettes and take their box curl adjoint to obtain $J_l$, exactly orthogonal to all box gradients. Away from the boundary $J_l$ equals the truncated stationary flux. On $O(l^3)$ boundary edges it has bounded second moments for each fixed $\epsilon$. Restrict $z=\lambda Ls_*$ to interior rows, giving $z_l$, and use the adjoint of (3) from those rows to internal edges to set $y_l=J_l-L_{\rm int}^*z_l$. For every correction in (4) its unnormalized energy is at least

$$
   2\operatorname{Re}(K v,J_l)-2\|y_l\|^2-\lambda^{-1}\|z_l\|^2 .   \tag{5}
$$

This is the two squared-norm inequalities with linear tests $y_l,z_l$. The contribution of $d\xi$ cancels exactly since $y_l+L_{\rm int}^*z_l=J_l$. At fixed $\epsilon$ the boundary loss divided by $l^4$ tends to zero in mean by Cauchy–Schwarz and the finite per-edge second moments. In the interior $y_l$ differs from $s_*/2$ by just the truncated-away part of $J$. Sending $\epsilon\downarrow0$ removes that difference in mean square. At the stationary limit, $(Kv,J)=(s_*,J)$ by orthogonality to $w$, so (5) is exactly the stationary minimum in the limit. Together with the upper trial this proves convergence in probability of (4) to that deterministic form. Applying it to a fixed spin-color basis and to all its sums and imaginary sums gives convergence in matrix norm on the twelve-dimensional constant space. This step keeps the boundary correct for both the Neumann energy and the squared Dirac term.

**The measured coefficient.** Work in midpoint edge phases with $\widehat k_i=2\sin(k_i/2)$, $c_i=\cos(k_i/2)$. Then $\sum_i \widehat k_i^2=2W$, $\sum_i\widehat k_i A_i=0$. The incoming term of (3) has phase $e^{-ik_i/2}$ and the outgoing term $e^{ik_i/2}$, so its scalar part on $Kv$ is proportional to $\sum_i \widehat k_i K_i v=0$. Its spin part is $LKv=\sum_i \gamma_i c_i K_i v$. For a vertex correction at momentum $k$, the edge norm has zero cross term with the transverse $K v$. Its variable part in (4) is consequently

$$
              W\|\xi\|^2+\lambda\|\widehat D_0\xi+LKv\|^2 .       \tag{6}
$$

Since $\widehat D_0^*\widehat D_0=\widehat D_0\widehat D_0^*=D(k)I$, its minimum is $\lambda W\|LKv\|^2/(W+\lambda D)$. The three independent colors give $\sum_{j\;\mathrm{Pauli\ colors}}(2e_j\times)^*(2e_j\times)=8I$ in the original adjoint metric. Contract the remaining two gammas against the real symmetric midpoint transverse covariance, and use the Clifford anticommutator. The spectral density of $\|LKv\|^2$ is

$$
 \frac{8\|v\|^2}{2W}
     \left[\sum_i c_i^2-\frac{\sum_i\sin^2 k_i}{2W}\right]
   =\frac{8\|v\|^2}{2W}\left[4-\frac{D}{2W}\right].               \tag{7}
$$

Here both sums count the four fine axes, $\sum_i c_i^2=4-W/2$ and $\sum_i\sin^2k_i=D-W^2$. The constant edge cost per $\|v\|^2$ equals $12G_4(0)$, where $G_4(0)=\int(2W)^{-1}d^4k/(2\pi)^4$. Thus for fixed $\lambda$ the large-box matrix (4) is a scalar identity in the limit with coefficient

$$
 12 G_4(0)+4\int\frac{\lambda}{W+\lambda D}
                  \left[4-\frac{D}{2W}\right]\frac{d^4k}{(2\pi)^4} . \tag{8}
$$

The integrand is nonnegative by its transverse-projection derivation. As $\lambda\uparrow\infty$ its total increases to $12G_4(0)+\int(16/D-2/W)\,d^4k/(2\pi)^4$, which is (1). All integrals are over the Brillouin zone, with integrable order $|k|^{-2}$ at the origin. The order of operations is to choose a sufficiently large fixed $\lambda$ for the desired $b$, then choose a sufficiently large fixed box size, then refine the original lattice.

**Counting genuine near-zero singular vectors.** Let $P$ be their full right singular projection. On its unit vectors $u$, $\|D_m u\|\le h$ and $\langle u,Wu\rangle\le h-m\le b/\beta$. Also $\|D_0 u\|^2=o(\beta^{-1})$ uniformly. For $m\le0$ both $h$ and $|m|$ are $O(\beta^{-1})$ by the hypothesis. For $m\ge0$, expand $\|D_m u\|^2=\|D_0u\|^2+2m\langle u,Wu\rangle+m^2$ to obtain $\|D_0u\|^2\le(h-m)(h+m)=o(\beta^{-1})$; if $h<m$ there are no such vectors. Hence for fixed $\lambda$ the positive form used in (4) is at most $(b+o(1))/\beta$ on this entire subspace.

Choose $b<b_1<b_2<$ the coefficient in (8) for the selected $\lambda$. Mark cubes whose lowest true box-form eigenvalue is at most $b_2/\beta$, including all uncovered sites in the tiling as marked. On sufficiently large $N$ the lower form bounds give $\operatorname{Tr}(\mathbf1_{\rm marked}P)\ge (1-b_1/b_2)\operatorname{rank}P$. To bound this marked-site trace use the **ordinary** $W$ cutoff $Q=\mathbf1_{[0,A/\beta]}(W)$ for fixed $A>b$. Then

$$
 \operatorname{Tr}(\mathbf1_{\rm marked}P)
  \le 2\operatorname{Tr}(\mathbf1_{\rm marked}Q)
     +2(b/A)\operatorname{rank}P
  \le 2 C e^A\beta^{-2}|\mathrm{marked}|+2(b/A)\operatorname{rank}P.
$$

Indeed split each vector into the two $W$ spectral pieces and use the scalar heat diagonal bound on $Q$. Choose $A$ large enough to absorb the last term. The bound holds for every translated tiling, and averaging the translations removes the incomplete boundary strips at relative cost $O(l/N)$. Thus a fixed positive count at scale $V/\beta^2$ requires a fixed positive density of marked box origins.

With a fixed intermediate threshold between $b_2$ and (8), the [pure Lipschitz-pressure argument of the Neumann bound](critical_mass_maxwell_neumann_edge.md) applies to these box forms as well. Their fixed-chart leading matrix is a quadratic function of the rooted Maxwell curls by (4), so its smallest eigenvalue is Lipschitz on each bounded fluctuation chart. The uniform chart expansion dominates the marked indicator by a bounded Lipschitz majorant with arbitrarily small Maxwell expectation after increasing $l$ and then the chart radius. A positive density of boxes with nonpositive real plaquette parts separately costs order $\beta V$ in the action. The remaining marked-density event has pure probability at most $e^{-c_a V}$ by the cited translation-average bound. [Comparison with the signed sea and every $F_j$, $j=o(V)$](arbitrary_sea_rough_low_modes.md) preserves a strict negative rate. The deterministic heat count $\operatorname{rank}P\le C(1+V/\beta^2)$ follows by min–max on $W$ alone from its bound on $P$. Integrating the resulting tail proves (2).
