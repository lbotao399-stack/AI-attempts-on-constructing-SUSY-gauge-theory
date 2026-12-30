# Local overlap and a gap-free cofactor metric at the original Wilson mass

C14/C18 companion to global_floor_obstruction.md. Input main 2bc49aaff6fcbe8e9540c05a3938772989327073. Same fields, orientation and seams as proof.md. No change to the signed measure or a source prescription.

## 1. Deterministic local singular-mode overlap

Let P_epsilon be the right singular projection for D_m on singular values <=epsilon. Put s=epsilon-m. If s<0 the projection is zero by accretivity. For s>=0, every vector in its range obeys <v,Wv><=s||v||^2, with W the original scalar-spin Wilson hopping Laplacian. For u>0, therefore ||(W+u)^(1/2)P_epsilon|| <= sqrt(s+u). Taking the product with the adjoint and conjugating by (W+u)^(-1/2) gives the operator inequality

    P_epsilon <= (s+u)(W+u)^(-1).                                                (1)

It is valid even with coarse gauge links frozen, needs no approximation of the original compact backgrounds, and is not an asserted gap.

The convergent walk expansion of (W+u)^(-1) is dominated, entrywise in spin-color operator norm, by the free scalar periodic Green function G_(N,u)(x-y): replace each product of adjoint links and seam signs by its norm one. On N^4 sites, N>=2 and V=N^4, the scalar diagonal obeys

    G_(N,u)(0) <= 1/(uV) + 5/2.                                                  (2)

Indeed a nonzero Fourier mode with centered integer coordinates k has Wilson eigenvalue at least 8 max_mu |k_mu|^2/N^2. Its shell of radius r in that max norm has at most (2r+1)^4-(2r-1)^4 = 64r^3+16r <= 80r^3 sites. The nonzero-mode sum is at most [80 sum_(r=1)^floor(N/2) r]/(8N^2) <= 5/2. The zero Fourier mode is free periodic, not an assertion of a zero mode in the physical AP background.

Consequently the exact low-mode overlap of each row F supported at one site satisfies, optimizing u (and taking u→0 at s=0),

    ||P_epsilon F^*|| <= (sqrt((5/2)s) + V^(-1/2)) ||F||.                         (3)

For a general row, use the explicit bound (s+u) sum_(x,y) ||F(x)|| G_(N,u)(x-y)||F(y)|| for the squared overlap. These estimates also apply to exact zero modes at epsilon=0, m<=0. Thus the determinant of F restricted to the kernel, at the saturation threshold in proof.md, is bounded in terms of actual local row overlaps, not merely the global dimension. This does not assert that the nonzero local overlap has a lower bound on any gauge region.

## 2. Local metric for all saturated and nonsaturated cofactor coefficients

Let epsilon>0 and |m|<=epsilon. Use m_+=sqrt(m^2+epsilon^2), Delta=m_+-m, B=W+m_+ and D_+=D_m+Delta I as positive-mass comparison data. No auxiliary measure is used to define any observable. For the skew matrix A=C D_m, take its unitary Takagi skew-pair coordinates and simultaneously, on just the weak pairs with lambda_j<epsilon, interpolate each lambda_j linearly between -epsilon and +epsilon. The source coefficients of the complete ordered Majorana integral are separately affine in these pair coefficients; expansion of the pair Gaussian supplies each at most once. Thus the full polynomial is the convex combination of the corner polynomials. Each corner A_sigma is skew, with minimum singular value >=epsilon and Pfaffian modulus B_epsilon(U), the positive floor product of proof.md. It is not asserted that a corner is a physical gauge background.

Set D_sigma=C^(-1)A_sigma, G_sigma=D_sigma^(-1), and G_+=D_+^(-1). The corner changes each adjusted pair by at most 2epsilon in norm, so E=D_+-D_sigma satisfies ||E||<=Delta+2epsilon< (9/2)epsilon. Also ||G_sigma||<=1/epsilon. The **ordered** resolvent identity at two invertible matrices reads

    G_sigma = G_+ + G_+ E G_+ + G_+ E G_sigma E G_+.

Now D_+=B+K with K^*=-K; factoring through B gives ||B^(1/2)G_+ B^(1/2)||<=1, since the polarized middle matrix is I plus a skew-adjoint operator. Because B>=m_+ I and m_+>=epsilon, the three terms give

    ||B^(1/2) G_sigma B^(1/2)|| <= 1 + (||E|| + ||E||^2/epsilon)/m_+ < 26.        (4)

The original spin-scalar W respects the charge transposition B^T C=C B. Hence the skew corner covariance commuted through the two half-metrics is

    B^(1/2) A_sigma^(-1) B^(T/2) = B^(1/2) G_sigma B^(1/2) C^(-1)

and has norm less than 26. For any 2p-row mark F, apply the Gram/compression argument of proof.md to F B^(-1/2) and this bounded skew matrix. Corner Gaussian evaluation and the convex mixture, with volume orientation retained, give the fixed-background bound

    |I_A((F_1 psi)...(F_(2p) psi))|
      <= B_epsilon(U) 26^p sqrt(det(F B^(-1) F^*)).                               (5)

All exact kernels stay inside the mixture; no inverse of the original A is used. The empty coefficient obeys (5) with the empty determinant one. By Hadamard and (2), each one-site row costs at most sqrt(26*(5/2 + 1/(m_+ V))) times its norm. In particular there is no epsilon^(-1/2) price per row when epsilon V is bounded below. For arbitrary transported rows the kernel comparison in §1 gives the actual gauge-dependent or deterministic Green-metric upper bound. On a finite external source list, sum (5) over all even row subsets with their existing radii; independent explicit contact factors multiply in the coefficient norm. This does not delete collisions, parity sectors, or high-degree terms.

Comparison with the original signed partition at the same mass gives the finite-cutoff estimate from proof.md; the remaining factor is integral B_epsilon dmu_g / Z_m. The global_floor_obstruction.md proves that this factor cannot have a volume-free bound with a fixed global floor at fixed coupling. The gain in (3) and (5) is on local overlap and row cost, not on that scalar factor or the needed renormalized source normalization.

## Distinction from existing work and remaining supplier

- PR #196 already proves a local kinetic low-rank lift, a heat **count** for its Dirichlet kinetic projections, and covariance/source tests using the exact reduced defect operator. Equations (1)–(3) instead concern the actual original unlifted right singular projection, and (5) is an inverse-free full source envelope across its singular strata. The artificial global floor does not replace #196’s reduced-sign law, and its normalization cannot be used as a volume-free surrogate.
- PR #278 and #280 prove conditional complete transport; neither the physical-resolution coefficient/scaling hypotheses nor the joint local defect sign probability on the actual tuned history is supplied by (5).
- PR #287 needs zero exclusion for the actual homogeneous Ward-mass chart, not a pointwise positive-mass accretivity or a bare local source mark gap. The signed pressure condition remains open. No milestone points, fixed-cutoff uniform physical-source conclusion, or Lean verification are claimed. The supplied exact check covers shell/packing constants, not cutoff-uniform normalized estimates.
