# R112: actual all-site stress first-mark envelope and inverse-logarithmic diagonal hard-plane concentration

D06 Issue #300 / PR #303 original Wilson–Majorana, R111 input 1cebf97f3930150e69e292617e18ea11b633ff0a. Root native candidate pending independent review. This extends actual R95's uniform *plaquette energy* comparison to the full unmodified common-cell stress first marks, then combines that comparison with R111 actual hard-clock transfer. It is not power-law decay in physical a; no full angular or D06 claim.

## 1. The actual common-cell gauge tensor uses the R95 exterior Ward

Use R95 actual_quantitative_maxwell.md blob 501831e0ab5fa1987532bb0e93731e3199a712a7, Eq.(3),(8), L=floor(beta^1/4), delta=O(beta^-1/8), on the common strict inner negative subpole and K_cal=1 calendar of R111. (R95 broader K statement used here only on the overlap with R111's hypotheses, **not the separate adjoint-overlap route**.) Use R111 stress_contact_thermal_candidate.md blob a24c2d5642d9be4d0cf15662929cd505b505bdb7, §2 (Hessian comparison), §3 Eq.(2) (first marks), for the true complete affine Wilson stress kernel and source comparison. We keep the unmodified E14 gauge (19), Haar (8), fermion (30), exactly the common-cell symmetrization of native_stress_candidate111.md 4bdf72ddcc85b10cab6873270fa63bec573754a5, the same original operator as spectral_stress_candidate.md 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b.

Write each corresponding centered real bounded-history first mark t_{ab}(x)=g_{ab}(x)+h_{ab}(x)+s_{ab}(x) (all centered per selected mass) for the positive compressed actual mu_r, with gauge g, Haar h, affine fermion log first derivative s. Unmodified gauge g is beta/4 times a fixed finite degree-two clover stencil, including trace subtraction and the fixed center averages. In the notation R95, U=cI+T(u) and scaled face color F_p=sqrt(beta) u_p in a common rooted chart; scaled clover is the arithmetic mean of four oriented face components (E14 F=1/8 sum[U-U^-1]). At any observed center its actual clover face transport to the chart root differs from the stored rooted oriented primal face by conjugation along a bounded local rooted rail. The difference of the two conjugation factors from identity has L² <=C sqrt((1+L)/beta) by R95(3). For a fixed degree product of face/clover components and any held B of fixed L^p, p>2, replace the finite rails by identity in the rooted coordinates, using Holder with one rail L² deviation, the fixed moment bounds of the plaquettes, and 1/2+1/p<1. The error is O_p(beta^-3/8)||B||_p. This replacement is in a *single common chart per evaluation*, not a pointwise uniform gauge transformation on the entire torus; colored contractions are only taken after transporting to the same root. The complete g polynomial has uniform all fixed L^p from the plaquette moments.

For two stress sources at d_infty(x,y)<=C L choose one common R95 chart enlarged by a fixed multiple L containing both finite stencils and their Green tests. Apply (8) with B=1 iteratively through their degree-four products (one centered mean separately). This supplies their actual Gaussian Wick covariance C_Max,ab;cd(h) for the same clover stencil and three-color F field with covariance 4Pi of R95. For d_infty>C L, use one chart around x, take B=g_{cd}(y) (centered) as the held gauge-invariant exterior spectator with uniform fixed L^p, and apply (8) to the two factors of g_{ab}(x). This gives an actual one-sided conditional mean bound on g_{ab}(x): against arbitrary such outside B, centered g costs O(beta^-1/8)||B||_p. In the far range the known infinite-lattice Wick covariance is O(L^-8) since both cross face pairings obey |Pi(h)|<=C(1+|h|)^-4, including fixed shifts. Center on the actual mean, not the limit. Thus, uniformly at all anchors with shortest lifted separation h and fixed component pairs,

    |Cov_mu(g_ab(x),g_cd(y)) - C_Max,ab;cd(h)| <= C beta^-1/8,
    |C_Max,ab;cd(h)| <= C(1+d_infty(x,y))^-8.                         (1)

This uses R95 exterior recurrence for its stated arbitrary fixed-degree face product, not a false assumption of uniform convergence of all growing-field moments. Minimal torus lifts that differ by O(1) at the wrap alter only far tiny comparison values.

R111 gives uniform per-anchor ||s_ab||_2 <= C beta^-11/20 (actual same flat-mass AP first mark subtraction followed by centering), and ||h_ab||_2 <= C beta^-1. By same-law Cauchy–Schwarz, no independence between gauge and fermion,

    |Cov_mu(t_ab(x),t_cd(y)) - C_Max,ab;cd(h)|
        <= C beta^-1/8,
    |Cov_mu(t_ab(x),t_cd(y))|
        <= C[(1+d_infty(x,y))^-8 + beta^-1/8].                        (2)

This is uniform finite cutoff for **the positive gauge-history connected first-mark term**, not the entire signed full stress pair: the true direct fermion crossed loop L_{rs} and any specified local seagull still enter the full original Hessian. The direct loop is paid separately for the hard-reference computation below using R111's true exponential local bound. For the actual pure gauge-law t, this is a stronger quantified statement than the fixed-offset Maxwell/free limit alone. The beta floor is not a power in a, so (2) cannot imply uniform physical decay.

## 2. Positive transverse spectral concentration bound

Let G_{ab}(u,p) >=0 be the full unnormalized four-dimensional covariance Fourier symbol of the single actual stationary compressed first mark t_ab. This is positive by the true positive mu_r and translation invariance; the mass chosen/averaged is fixed as in R95. Let overbar G(p)=N^-1 sum_u G(u,p), the Fourier symbol of its equal-clock covariance G_space(z)=Cov_mu(t_ab(0,0),t_ab(0,z)). We do not replace the original signed transfer by that of mu_r.

Choose integer l=floor(beta^1/4) <<N and W asymp 1/N (or R111 joint calendar, W>=c/N and l W ->0). In three spatial axes take product of normalized Fejer polynomial kernels
    K_l(p) = prod_{j!=i} [l^-2 |sum_{v=0}^{l-1} exp(i v p_j)|²].
For all |p|<=C W, K_l(p)>=c_0>0 when l W small. Its inverse coefficients are a_z=prod_j (l-|z_j|)_+/l², nonnegative, support |z_j|<l, sum=1, max<=l^-3. For the finite torus l<N/2, expansion exact and no wrapping in these coefficients. Positivity of overbar G then gives

    V_s^-1 sum_(|p|<=CW) overbar G(p)
       <= c_0^-1 V_s^-1 sum_p K_l(p) overbar G(p)
        = c_0^-1 sum_z a_z G_space(z)
       <= C [l^-3 sum_z (1+|z|)^-8 + beta^-1/8]
       <= C beta^-1/8.                                             (3)

The sum in 3 dimensions is uniformly finite; the additive beta floor remains. No claim that the transverse soft momentum measure has order W^3; the Fejer ball is mesoscopic in lattice momentum width 1/l, not physical. This is actual weak spectral nonconcentration quantitative in log cutoff.

## 3. Actual hard clock source: diagonal gain alongside the odd-axis lane

For a single original stress component, its full signed Hessian H_ab at clock u, transverse p equals G_ab(u,p)+Lhat_ab(u,p)+sp by R111 source comparison. R111 direct trace/contact Fourier bound sup |Lhat|<=M_beta with M_beta polynomial (full lattice absolute sum using exponential range beta); rare volume prices consumed. Shift F=H+M_beta>=0, enlarge M if necessary. The constant shift changes only t=0 in the axis i inverse coefficients. At any of R111's fixed hard clock nodes, z(u_l) in a compact [c,C_*] subset (0,4), the actual native positive or negative reflection transfer slab (parity fixed by ab) yields the two-arc geometric-sum bound exactly as in odd_axis_reference_candidate112.md: the total positive measure <=|f_d|, and all |f_t|<=avg_u F. Thus for every fixed p,

    F(u_l,p) <= C avg_u F(u,p)
               <= C overbar G(p) + C M_beta.

Combine (3) and the transverse grid fraction O(W^3) (W>=c/N) to obtain
    V_s^-1 sum_(|p|<=CW) F_ab(u_l,p) <= C beta^-1/8 + O(W^3 poly(beta)).
The same holds for |H_ab| after adding M_beta at that same p, and for the shifted full component matrix's normalized quadratic forms through positive semidefinite shift and finite component Cauchy–Schwarz. Thus, for **diagonal** A and the diag/diag part of C/k^4, the lattice normalized hard interpolation errors are

    |E|_{L1_lattice(K_W)}, |G_diag,diag|_{L1_lattice(K_W)}
           <= C W^2 beta^-1/8 + O(W^5 poly(beta)).                  (4)

This replaces R111's generic W² poly(beta) absolute hard-node bound by a genuine inverse-logarithmic gain; paired with the separately proven odd-axis W^3 or W^4 lane, the mixed diag/off term is at most W³ beta^-1/16 poly(beta) (plus higher W terms; one may just use the prior W³ poly(beta)). All exponent statements are in normalized lattice measure; a unit physical profile has W^-3 price, so (4) **still fails to pay** the physical budget. We have not shown convergence of H at physical separation, source mixing, true DB/DC breaking, or H3. No route, score, or G change.
