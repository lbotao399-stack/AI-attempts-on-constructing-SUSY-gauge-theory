# A quadratic gap on every running mass strip after an exact spatial gauge marginal

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/C15, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Use the [complete marked marginal](independent_wilson_link_marginal.md) in the November QCD and chiral source conventions. For **each fixed** $b>0$ one finite block size gives a uniform $1/\beta$ singular floor for the *quadratic part* of the original gauge marginal at $m\ge-b/\beta$. We compute the accompanying multi-link four-gluino vertex and a cancellation for gauge-invariant insertions.

Partition each axis into intervals of integer lengths in $[L,2L]$, for fixed $L\ge5$ and sufficiently large $N$, keeping the original thermal seams. Use coordinates $0,\ldots,l_i-1$ on each interval, with $i=0$ denoting time. In each four-dimensional cell integrate all spatial bonds whose two endpoints have all coordinates positive in that same cell. Every temporal link and all other spatial links are held fixed. A plaquette cannot meet two cells' integration lists because their interiors are separated by a site layer. Thus the original pure Wilson conditional probabilities factor over cells. Inside each cell the links interact. Integrate the entire product of its Wilson factor, its original Majorana hopping exponential and the required gauge-dependent marked coefficients. Berezin extraction and the exterior integration recover the exact signed theory. The induced action contains the logarithm of each cell's normalized Grassmann polynomial. Its bilinear hop on a selected edge $e$ is the mean matrix $M_e=\mathbb E_{\rm cell}\operatorname{Ad}U_e$. This expectation uses the pure Wilson factor before Berezin extraction.

## Uniform angular fluctuations from a temporal string

Take a spatial vertex with coordinates $2,\ldots,l_i-2$ in each spatial direction. Its six-bond spatial star is integrated at every time $r=1,\ldots,l_0-1$. Choose a color rotation at one slice and transport its infinitesimal axis along the **fixed** temporal links of this vertex. Rotate the spatial star by the resulting gauge rotations at all these slices, multiplying their common unit angular speed by numbers $\phi_s$ with $\phi_0=\phi_{l_0}=0$ and $\phi_r=1$. This is a product of left or right Haar rotations on the selected bonds. Every spatial plaquette is invariant. In each of the six incident temporal plaquettes at step $s$ the relative rotation has adjoint angle $(\phi_{s+1}-\phi_s)\alpha$ at rotation parameter $\alpha$. The fundamental generator has eigenvalues $\pm i/2$. If $X$ denotes differentiation along the rotations and $E$ is the cell's original Wilson energy with its exterior plaquettes included, then
$$
 |X^2E|\le\tfrac32\sum_{s=0}^{l_0-1}(\phi_{s+1}-\phi_s)^2 .
$$
The sum is over the temporal steps of this star. Integration by parts twice in product Haar gives $\mathbb E(\beta XE)^2=\beta\mathbb E X^2E$, $\mathbb E XE=0$, and $\mathbb E Xg=\mathbb E[(g-\mathbb E g)\beta XE]$ for a real differentiable test $g$. Each identity holds on **every** fixed exterior.

For a unit real color vector take its image $F$ under the adjoint transport of an outgoing edge at the chosen slice. Orient the transport with its left gauge rotation at the chosen vertex. The vector $F$ has norm one. For each of two orthogonal axes perpendicular to $\mathbb E F$, take $g$ to be the component of $F$ along the corresponding unit derivative direction at $\mathbb E F$. Its mean derivative is $|\mathbb E F|$. These two components are orthogonal. Summing the two Cauchy–Schwarz inequalities and using $1-|\mathbb E F|^2$ for the sum of all component variances yields
$$
 1-|\mathbb E F|^2\ge
 \frac{4|\mathbb E F|^2}
 {3\beta\sum_{s\;\mathrm{temporal\ steps}}(\phi_{s+1}-\phi_s)^2}.
$$
A zero mean obeys the conclusion directly. Choose the piecewise linear tent from zero to one at $r$ and back to zero. Taking the supremum over the input vector gives
$$
 1-\|M_e\|\ge a_r=1-
       \left(1+\frac{4r(l_0-r)}{3\beta l_0}\right)^{-1/2}.
 \tag{1}
$$

## The quadratic shift

Use the three positive outgoing spatial edges at every eligible vertex. Each is counted once. Give such an edge the weight $a_r$ from (1) and every other edge weight zero. All mean transports are contractions. On a normalized field set $f(x)=\|\psi(x)\|$. Unitarity on frozen edges and the norm bound (1) on integrated edges show that the real quadratic form minus $m$ bounds the scalar half-Laplacian with coefficient $1-\max a_r$ plus the site potential which counts **half the weight of each incident edge**. The spin seam preserves this inequality. In a cell the mean of the potential is exactly the edge-weight sum divided by the cell volume. At fixed $L$, multiplying this mean by $\beta$ and taking $N\to\infty$ gives
$$
 \frac{l_0^2-1}{3l_0}\prod_{i\;\mathrm{spatial\ axes}}(1-3/l_i)
 \ \,\ge\ \frac{L^2-1}{3L}(1-3/L)^3 .
 \tag{2}
$$
Indeed there are $3\prod_i(l_i-3)$ outgoing edges per eligible slice, the product here over spatial axes, and $\sum_{r=1}^{l_0-1}r(l_0-r)/l_0=(l_0^2-1)/6$. The expansion of $a_r$ is uniform on the finitely many allowed lengths.

For the replacement of the potential by its cell mean, subtract the squared scalar counting mean of $f$ inside the cell against the centered potential. The remaining absolute error is bounded by $C\max a_r\|f\|_{2,{\rm cell}}\|f-\bar f\|_{2,{\rm cell}}$. The scalar Neumann Poincaré bound on a rectangle of side at most $2L$ gives $\|f-\bar f\|_{2,{\rm cell}}\le C L\|\nabla f\|_{2,{\rm cell}}$. Completing the square against the internal half-Laplacian costs $O_L(\beta^{-2})\|f\|_{2,{\rm cell}}^2$ uniformly in the exterior. Discarded boundary kinetic terms are nonnegative. Thus (2) is a lower bound on the uniform limiting stiffness coefficient of the real-part shift. At $L=18$ it equals $40375/11664>3$; it tends to infinity with $L$. For any prescribed fixed $b$, choose $L$ first so (2) exceeds $b$. This gives the asserted quadratic singular floor for every sufficiently large cutoff. It does not bound the propagator of the complete non-Gaussian marginal.

## The full leading interaction inside a fixed cell

Take first a cube of side $L$ with flat exterior. For imaginary fundamental quaternion coordinates per integrated spatial edge the Hessian at identity of the pure energy is $d_{\rm cell}^{T}d_{\rm cell}$ on one color, where $d_{\rm cell}$ takes the oriented boundary sum on every incident plaquette, extending the unselected bond variables by zero. The temporal plaquettes contain all squared temporal differences of each spatial bond variable, with zero values on the two bounding guard slices. Thus this Hessian is strictly positive. The global minimizer is unique: trace two on all temporal plaquettes makes each integrated spatial link equal its predecessor in the temporal frame, starting from a fixed identity link. Denote the inverse Hessian by $\Gamma$. Multiplying by $\sqrt\beta$ the centered local variables converge with all fixed moments to three independent real Gaussian vectors with covariance $\Gamma$.

For the original physical exterior laws, choose an exterior-only tree in the finite cell and its neighboring plaquette halo. Inside the cell use the fixed spatial guard slice and the fixed temporal strings for its spatial vertices. The extra vertices in incident plaquettes can be reached by the same temporal strings from the guard, extending the spatial tree on that slice inside the finite halo where necessary. Equivalently it suffices to fix frames on the closed cell with coordinate ranges $0,\ldots,l_i$, including the first guard of each neighbor: every exterior link of every incident plaquette lies in this rectangle, its time-zero slice is frozen, and all temporal links are frozen. Each fixed link in the resulting frame differs from identity by the holonomy of a loop of bounded size depending on $L$. Filling these finitely many contractible loops with elementary plaquettes and telescoping shows that a fixed-size excursion from flat in this frame implies a fixed-size plaquette defect in the rectangle. On a torus the frame is taken on its lifted patch; for fixed $L$ and large $N$ it cannot contain a topological cycle. The uniform integrability of the original scaled plaquette defects in [the independent-link proof](independent_wilson_link_marginal.md) implies that the probability of this excursion is $o(1/\beta)$, including within each fixed-negative sign sector where the plaquette estimate holds. The finite exterior tends to flat in probability.

In a fixed neighborhood of flat exterior the implicit function theorem supplies a unique nearby minimum, uniformly nondegenerate in coordinates centered there. Compactness and the strict energy separation away from the flat minimum keep it globally minimizing after shrinking the neighborhood. In this paragraph the Hessian is taken in translated quaternion coordinates at that minimum. It tends to the flat Hessian as the exterior tends to flat. Uniform Laplace expansion follows by Taylor expansion in a fixed chart with a quadratic lower bound there and a fixed energy gap on its complement; Gaussian tails dominate every fixed rescaled moment. The one-link Grassmann expansion (4) of [the independent case](independent_wilson_link_marginal.md) now includes all local cross covariances. In the fixed exterior frames write $B_e(R)$ for the native hopping exponent and $L_i$ for its three unit-speed adjoint rotation generators. With fixed $L$ one obtains coefficientwise in physical $L^1$,
$$
 \beta\left[\log\mathbb E_{\rm cell}
    \exp\!\left(\sum_{e\;\mathrm{cell\ bonds}}B_e(\operatorname{Ad}U_e)\right)
      -\sum_{e\;\mathrm{cell\ bonds}} B_e(M_e)\right]
 \ \longrightarrow 2\sum_{e,f\;\mathrm{cell\ bonds}}\Gamma_{ef}
              \sum_{i\;\mathrm{color\ axes}} B_e(L_i)B_f(L_i).
 \tag{3}
$$
On the good neighborhood the centered rotation covariances multiplied by $\beta$ approach their displayed Gaussian values as the exterior tends to flat; centered moments of order $k\ge3$ cost $O_L(\beta^{-k/2})$. A finite Grassmann logarithm has bounded coefficients before scaling on every exterior. The bad-event probability above pays their scaling. The same limit holds in either specified Pfaffian-sign sector at a fixed negative mass. Equation (3) is a local coefficient result before taking the fermionic vacuum. The integrated marks still require their original conditional polynomials.

In the flat calculation global conjugation invariance gives a scalar mean $M_e=\rho_e I$. The quaternion rotation expansion gives $\beta(1-\rho_e)\to4\Gamma_{ee}$. For a repeated cube tiling, the same scalar Poincaré argument as in (2) replaces the resulting site potential by its cell mean at cost $O_L(\beta^{-2})$. The spatially constant first thermal plane wave gives the reverse bound with additional cost at most $1-\cos(\pi/N)$. Therefore the exact flat-exterior quadratic shift has limiting stiffness coefficient $4\operatorname{Tr}\Gamma/L^4$. The sum of the single-edge mixed-spin quartic traces per site has limiting stiffness coefficient $24\operatorname{Tr}\Gamma/L^4$. Cross-edge terms of (3) are additional couplings.

## Longitudinal directions and a gauge-invariant source

In each spatial slice take gradients of real site functions supported on the cube with coordinates $2,\ldots,L-2$, extended by zero. Every component of the gradient is an integrated edge. Its spatial curl vanishes even on boundary plaquettes. There are $(L-3)^3$ independent gradients. On their span the Hessian separates into the identity in a spatially orthonormal gradient basis times the one-dimensional Dirichlet second-difference matrix on $1,\ldots,L-1$. Its inverse has diagonal entries $r(L-r)/L$. In particular
$$
 \operatorname{Tr}\Gamma\ge (L-3)^3(L^2-1)/6.
 \tag{4}
$$
Both the quadratic mass term and its accompanying quartic trace can thus grow linearly in $L$ in stiffness units.

There is an exact cancellation for gauge-invariant scalar insertions when the Hessian in these directions is evaluated at flat links. For any spatial potential $v$ in this inner cube, temporal Dirichlet profile $h_r$, and one fixed color generator, put the link in each spatial direction equal to the exponential of $h_r$ times the oriented spatial difference of $v$, with arbitrary common real amplitude. Take temporal links identity. Multiplying at site $(x,r)$ by the gauge rotation of the same color with angle proportional to $h_r v(x)$ (or its inverse according to link orientation) removes all of these spatial links and creates temporal links with angles equal, up to a global sign, to $v(x)(h_{r+1}-h_r)$. This is an exact abelian calculation inside $SU(2)$ at every amplitude. It preserves the seams and every gauge-invariant fully contracted marked coefficient, including the undivided Ward rows. Consequently their second directional derivatives on the two paths coincide.

Let $D_t$ be the Dirichlet temporal difference on those profiles and $D_s$ the spatial gradient on those inner-site functions. Summing the preceding identity in an orthonormal eigenbasis of $D_t^T D_t$, an orthonormal basis of spatial gradients and each color converts the gradient part of the Gaussian Hessian contraction into a temporal-link contraction with covariance
$$
 [D_t(D_t^T D_t)^{-1}D_t^T]\otimes(D_s^T D_s)^{-1}.
 \tag{5}
$$
Each spatial gradient basis vector comes from a potential; their summed outer products give the inverse spatial Dirichlet form in (5). The time factor is an orthogonal projection of rank $L-1$. The spatial trace per site of the inverse is bounded absolutely: on the cube of side $n=L-3$ its Dirichlet eigenvalues are $4\sum_{j\;\mathrm{axes}}\sin^2[\pi k_j/(2(n+1))]$, $1\le k_j\le n$. Their reciprocal sum is at most $C(n+1)^2\sum_{k\;\mathrm{modes}}|k|^{-2}\le C(n+1)^3$. Hence the trace of (5) per four-dimensional site is bounded independently of $L$. This removes the linear variance growth in (4) from this part of a gauge-invariant Hessian tested in operator norm. Bounds for the actual size of the Ward Hessian and for the remaining nonlinear marginal are still required at the interacting critical mass.

[Full exchange graph and exterior contribution](spatial_block_one_loop_mass.md). [Exact replay](check_spatial_block_wilson_marginal.py). Distinct OpenAI Codex AI reviewer `transfer_review` contributed the collective star rotation, finite-cell conditional law and the temporal Dirichlet comparison.
