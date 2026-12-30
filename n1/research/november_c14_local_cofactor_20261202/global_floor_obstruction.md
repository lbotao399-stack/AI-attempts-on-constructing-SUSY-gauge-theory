# An actual-law volume obstruction to a global Wilson singular-pair floor

C14/C18 continuation by the ChatGPT internal saturation lane under project owner Li Botao. Input main 2bc49aaff6fcbe8e9540c05a3938772989327073. This is a no-write companion audit, not a claim for occupied issues #145 or #153, and no milestone change is requested.

## Statement

Use the original SU(2) compact Wilson gauge integral and one adjoint Wilson–Majorana field on an even N^4 torus with periodic spatial spinors and antiperiodic temporal spinors. Wilson parameter one, canonical real mass m, and original orientation p_m(U)=Pf(C D_m(U))/Pf(C). Take 0<epsilon<=1 and |m|<=epsilon/8. Set B_epsilon(U)=product_j max(lambda_j(U),epsilon), taking one lambda_j from each repeated pair of singular values of the skew matrix C D_m. Let Z_m be the original signed thermal partition; dmu_g contains the original Wilson gauge weight at any finite beta>=0. There exists a constant c_(beta,epsilon)>0 independent of N and m in this interval such that, with R=ceil(120/epsilon),

    integral B_epsilon dmu_g / Z_m >= (1+63 c_(beta,epsilon))^(floor(N/(R+2))^4).        (1)

Thus at fixed cutoff and coupling, a positive floor on *all* singular pairs incurs extensive volume loss even at m=0, where there is no Pfaffian sign cancellation. The estimate also holds at the stated small negative masses with the original signed denominator. No claim is made about the sign or fluctuation gap on the physical logarithmic trajectory, or about a floor restricted to source-visible modes.

## Compact local cap and 12 actual Wilson trial directions per good cube

Tile floor(N/(R+2))^4 disjoint boxes of side R+2 using integer coordinates in the fundamental period, keeping the side-R core at offsets 1,...,R in each direction. Distinct one-link dilations of the cores are disjoint, including across the periodic wrapping. Let J be the set of positive links having at least one endpoint in a given core; r=4(R^4+R^3). Let the local event be that each such fundamental link lies within SU(2) angular radius alpha=epsilon/128 of identity. Its adjoint action then satisfies ||Ad(U_e)-I||<=2alpha.

Let phi be the normalized product of the four first Dirichlet sine vectors on the core, extended by zero. For the corresponding free antiperiodic Wilson action write D_0(I)=W_0+K_0, with W_0 positive scalar and K_0 the skew kinetic part. They commute. On each of the 12 constant spin-color columns with this same scalar profile the Dirichlet energy is lambda_D=4(1-cos(pi/(R+1))), bounded by 2 pi^2/(R+1)^2. The free Fourier symbol has W_0<=8 and K_0^* K_0<=2 W_0, so ||D_0(I) phi||<=sqrt(10 lambda_D)<15/(R+1) for every unit spin-color vector. The norm difference from changing the active links is at most 8*2alpha, because each of eight Wilson hops is multiplied by a spin projector of norm one and only the J links can act on the supported columns. The mass shift costs |m|. Thus on the cap,

    ||D_m(U)v|| <= (15/(R+1) + 16alpha + |m|) ||v|| < (epsilon/2) ||v||

on the full 12-dimensional core trial space. Images from distinct core trial spaces are supported on disjoint halos. Their direct sum obeys the same inequality. By the singular-value min–max principle, for g(U) good cubes there are at least 12g(U) singular directions at or below epsilon/2, hence at least 6g(U) complete singular pairs in the global product. Almost everywhere this gives

    B_epsilon(U) / |p_m(U)| >= 2^(6g(U)) = product_j (1+63 1_(good_j)).

The zero set is Haar-null: the Pfaffian is a real-analytic polynomial of the original link variables, and at U=I the even temporal antiperiodic momenta have nonzero temporal sine, so D_m(I) is nonsingular at every real m under consideration. No gauge backgrounds or singular terms in the integrals are discarded by this measure-theoretic step.

## The cap probability in the original absolute weight, uniformly in frozen exterior

For the lower bound introduce the original absolute law dnu_m=|p_m| dmu_g / Z_abs,m. It is only a proof device: Z_m>0 by the original signed thermal transfer theorem, and Z_m<=Z_abs,m. The ratio on the left of (1) is at least E_(nu_m)[B_epsilon/|p_m|]. At m=0 p_m>=0 by continuity from strictly positive real mass, so nu_0 is exactly the original physical gauge marginal.

Freeze all links outside a given J. The unrestricted compact-slice formula in PR #199 (fd7156fe4d269f8da724f048be1c745d05cd7e8b, n1/research/stage45_wilson_local_sublevel_20261128/local_pfaffian_sublevels.md, section “Why the adjoint link degree is two”) says the full Pfaffian is of degree <=2 in entries of each adjoint link separately; it is not just a chart assertion. For the qualitative result only a fixed finite degree is needed: one varied link changes entries at its two endpoint spin-color sites, and an individual Pfaffian monomial uses only finitely many slots there. Regard the actual restricted functions as a fixed finite-dimensional space of real-analytic functions on SU(2)^r. The two quantities integral |f| over the full group and over the fixed cap product are both norms on that space: if the latter is zero, analyticity and nonempty cap interior give f=0 identically. Norm equivalence supplies b_(epsilon,r)>0 for the ratio, independent of frozen exterior, the Pfaffian coefficients, N and m. This applies to all fibers with nonzero conditional denominator; zero-polynomial fibers have zero marginal measure.

For an explicit optional constant use #199 Eqs. (3)–(4). On the cap product, successive concentric interpolation toward the identity-centered hemisphere, using evenness in each quaternion, gives F_cap >= [(alpha/(pi/2))^4/C0]^r F_full. The product-cap sublevel estimate of exponent 1/(4r) leaves at least half the cap product with |p_m|>=(2r C1)^(-4r) F_cap. The small one-cap Haar volume is at least c_H alpha^3. Thus one may set

    b_(epsilon,r) = (c_H alpha^7)^r / [2 C0^r (pi/2)^(4r) (2r C1)^(4r)],

where C0=5(2pi)^4, C1=256, c_H=8/(3pi^3). Independently of this explicit bound the norm-equivalence proof is sufficient.

For the original Wilson gauge action price sum S = sum_plaquette (1-Re tr(U_p)/2), each varied link affects at most six plaquettes and the price of each is in [0,2]. The conditional oscillation of S is at most 12r, regardless of exterior; this uses the original compact configuration and does not assert its cap is near a conditional minimizer. The gauge factor therefore multiplies the conditional lower probability by at worst exp(-12 beta r). Taking c_(beta,epsilon)=exp(-12 beta r) b_(epsilon,r) proves the uniform conditional lower bound given all exterior links.

The different J are disjoint. For any one cube all the other good-cube indicators are measurable with respect to its exterior. Iterated conditioning gives E_(nu_m) product_j (1+63 1_(good_j)) >= product_j (1+63 c_(beta,epsilon)). Combining with the spectral bound gives (1). No independence, truncation, or replacement of the actual p_m by a positive pointwise model is used.

## Transfer audit, limitations, and next proof target

- This is a lower bound on the cost of a *global* positive singular-pair floor. A strictly local source envelope can avoid imposing a cutoff on remote singular pairs. PR #196 is already a sharp contrasting proof direction: low localized defect modes are kept, signs are recovered from their reduced Pfaffian, and the envelope can equal the physical Pfaffian on joint good histories. The present lower bound does not evaluate its reduced orientation, source overlaps, or gauge-integrated bad-event probability.
- Physically running beta=4 log N/K with epsilon possibly of order 1/log N is not covered by a useful asymptotic lower bound: even with epsilon fixed, the crude cap factor is N^(-48r/K); if epsilon shrinks, r grows. The fixed-coupling volume obstruction cannot be relabeled a failure of the tuned logarithmic trajectory or of a source-weighted local pressure theorem.
- #280 retains singular sectors using complementary cofactors and leaves its signed-screen/cofactor hypotheses L1–L2 open. #278 assumes the common terminal and localization suppliers. Their published finite conditional algebra is not duplicated here; (1) identifies which naive proof device cannot supply their required volume-independent majorant. #287 requires a complex disk with no zeros of the complete *homogeneous* Ward-coordinate partition. The mass-probe zero-free result already on main (n1/research/intrinsic_covariance_20261125/local_mass_sources.md, §§4–6, especially Eqs. (16)–(22)) is only volume-free for bounded marked support. None of this proves or disproves #287's disk. In November chiral ContinuumIngredients.lean, BareMeasurementsOnOnePath.on_elected, lines 157–166 at 986dd35e0c0c930b90b0cd5886fb066ff7126be0, the lower vacuum-screen bound is for the chosen same history; (1) explains why a global floor comparison need not furnish it.
- The appropriate repair target is a same-law **localized** screening estimate for the reduced defect sources that have non-negligible overlap with the marked physical region, or estimates directly on the signed transfer moment hierarchy. One cannot pay for every distant low mode and then remove those costs by calling the scalar factor a vacuum subtraction, since the numerator in (1) divided by the actual denominator already exhibits the cost.

Exact verification: companion JS replay tests the R+2 packing geometry for R=1,2,3,4, all active-link counts and the rational inequalities used in the constants. The upper/signed source estimates are in the separate local-Gram continuation. The substantive lower bound is the written analytic argument, not a numerical gauge simulation or formal Lean theorem. C14/C18 and the project score are unchanged.
