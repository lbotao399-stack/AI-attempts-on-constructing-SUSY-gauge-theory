# Omitting the constant pair

Let $K$ be either of the two transfers and $M\ge1$. All coordinates in this note are in units of the testing lattice. Spin indices start at zero. The array convention absorbs any common factor $h^2$ in [Fields (3)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md#L112-L125). For $h\ne0$ use $h^{-2}$ times the stencil if that factor is kept outside the reading.

## One mixed entry

For fixed colour $c$, take the atoms
$$
    p=(e_3,2,c),\qquad a=(0,0,c),\qquad b=(0,1,c).
$$
Use the Fourier convention $e^{ip\cdot x}$ for the test wave. On multiplying by a first-degree coordinate, a symbol derivative contributes $-i$. A plus slot sees $1-P$. The $(0,2)$ entry of $i\Gamma\gamma_3$ is $i$. Thus the coefficient of $a$ in the test of $p$ is
$$
  (-i)\frac{-i}{2M\theta_M}=-\kappa,\qquad
  \kappa=\frac1{2M\theta_M}=
  \begin{cases}
  (1+M^{-1})/4 &\text{box},\\
  1/2 &\text{smooth}.
  \end{cases}
$$
[`donor_mixed` and `mixed`](ReadingFit/OffDiagonal.lean) use the original four-spin matrices. [`read_one`](ReadingFit/Omission.lean) gives the full reading $x(p)-\kappa x(a)$ for a column whose other constant entries at $c$ vanish.

Write $S$ for the one-slot test acting on arrays. By triangular inversion there exist unique arrays $x_c,y_c$ with $Sx_c=\delta_a$, $Sy_c=\delta_b$. Their constant entries are the same as those of the two deltas. Hence $x_c(p)=\kappa$. Multiplying plus entries by $i$ and minus entries by $-i$ gives
$$
     S(\rho x_c)(p)=-2i\kappa,\qquad
     S(\rho y_c)(b)=i,\qquad S(\rho x_c)(b)=0 .
$$
See [`seed_after`](ReadingFit/Missing.lean). The sign of the first term changes with the Fourier convention. Its norm does not.

## Two slots

Use the unnormalized alternating product
$$
    A(u,v)=\sum_c\{ x_c(u)y_c(v)-x_c(v)y_c(u)\}.
$$
[`pair_test`](ReadingFit/Pair.lean) applies the same test to both entries before taking this determinant. By [`seed_colour`](ReadingFit/Colour.lean) each seed is a copy in just its specified colour. The two-slot coefficient is therefore the invariant colour contraction, with no conjugation. It vanishes on the projected pair of any positive total order. The projected reading at $(a,b)$ is $1$. After rotating the array, the projected reading at $(p,b)$ is $2\kappa$. This is [`even_turn`](ReadingFit/Even.lean).

## A finite stencil at every prescribed order

Fix $d\ge1$. On $Y=\{0,\ldots,d\}^4$ use the one-dimensional Vandermonde matrix $V_{ij}=i^j$. For a seed in colour zero put
$$
  f(z,s)=\sum_{\alpha\in Y}x_0(\alpha,s,0)
       \prod_\mu (V^{-1})_{\alpha_\mu z_\mu}.
$$
Use $y_0$ for the second set of weights $g$. Summation against $z^\beta$ gives exactly $x_0(\beta,s,0)$ for each $\beta\in Y$, including all orders $|\beta|\le d$. This is [`dual_grid`](ReadingFit/Grid.lean) and [`stencil_deg`](ReadingFit/Stencil.lean).

Use the [ordered coordinate path](ReadingFit/Paths.lean) from the origin to $z$, with link product $U_z$. For spinor test sections with three adjoint colours define
$$
  F_U(\xi)=\sum_{z,s} f(z,s)\operatorname{Ad}(U_z)\xi(z,s),\qquad
  A_U(\xi,\eta)=F_U(\xi)\cdot G_U(\eta)-F_U(\eta)\cdot G_U(\xi).
$$
Under a site transformation $h$, the factors transform as $U_z\mapsto h_0U_zh_z^{-1}$ and $\xi(z,s)\mapsto\operatorname{Ad}(h_z)\xi(z,s)$. Orthogonality of the real adjoint representation proves [`local_invariant`](ReadingFit/Bilinear.lean) for all links. At identity `local_flat` identifies the coefficients with the finite moment arrays. [`actual_short`](ReadingFit/Finite.lean) gives agreement with $A$ through doubled weight $6+2d$. Projection only lowers the required order and the turn preserves it. Thus the readings above are unchanged through this weight, including the exact failure [`actual_rotated`](ReadingFit/Failure.lean).

The example concerns the sublist of pure spinor tests at identity. It establishes no cancellation of unspecified curvature derivatives, no bound on the price as $d$ grows and no occurrence in an interacting trajectory. A different finite stencil is allowed at each prescribed order. The untruncated formal array does not establish one finite stencil for all orders. The original lower-closed menu includes the constant pair and detects the example.
