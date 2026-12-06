# A nonzero pair-weighted physical intrinsic contact on the original signed window

D06 Issue #300 / PR #303, input 2110f35bf8b7053bcdda9c2d90cc7b0864677334. Human operator Renko6626; native ChatGPT Astra (astra_measure), distinct native AI audit (counterexample), root integration. No Codex. Use exactly the compatible cubic strict-subpole logarithmic running, fixed P=aN, beta=4 log N/K, -b/beta<=m<=0 and original AP signed law of [subpole_bare_scalar_angles.md](subpole_bare_scalar_angles.md) and [subpole_average_contact.md](subpole_average_contact.md), with the same PR #53 pin 548321c0d44bf166c895ad11d69bf25978425a54. Keep the physical logarithmic mass first shift a phi. This is a particular contact prescription, not an arbitrary third derivative of the unmodified physical mass field functional.

## Complete paired source

Let Y_y be a uniformly bounded real translation-covariant gauge-scalar stencil (it may depend on beta), common to all quantization normals; |Y|<=M. Attach Y(y,z)=(Y_y+Y_z)/2 to each bilocal marked pair in the intrinsic equal-normal-slice residual after the state-INDEPENDENT exact diagonal mark has been subtracted, as in [subpole_average_contact.md](subpole_average_contact.md). For a joint test F, set Delta_h F(y)=F(y,y)+F(y+h,y+h)−F(y,y+h)−F(y+h,y). With B_nu=x+W_tangential at x=1+m, use the actual ordered kernel

    H_nu,Y(F)=a²/2 sum_{y,h tangent to nu} Y(y,y+h) Delta_h F(y)
                               Pi_y B_nu^-1 Pi_{y+h} .

The sum including opposite pairs is real symmetric and gauge covariant, with spin identity on the full original 12 modes and actual spin-sign shifts. Define R_nu,Y(F)=M_T(H_nu,Y(F)), using the original normalized undivided Pfaffian derivative M_T from the earlier note. The marked stencil Y may depend on spacetime gauge links across the chosen quantization slice: therefore we define this insertion directly by its fieldwise scalar quadratic Pfaffian mark, NOT by invoking a bounded slice-transfer norm, and NOT by identifying it with a spectator-weighted full Hessian. Its coefficients commute with the Grassmann variables and the pointwise charge symmetry holds. At singular fields the derivative remains undivided. The diagonal subtraction is the same operator on all fields, not a spectator-specific numeric fit.

Let c_Y,N=omega_T(Y) denote the normalized unmarked gauge reading of Y_y (i.e. original signed expectation with no mass derivative in this notation). Translation invariance makes it independent of y. Let d^0_nu,h be the half-trace of the product of the offdiagonal flat P4 massless regularized inverse G0,delta and the flat B_nu^-1 at actual x, delta=beta^-1/16. Define b0,N,delta=(1/2) sum_{h tangent} h_i² d^0_nu,h for any tangential i. Use symmetric shortest-lift choices at torus ties. The result is

    (1/4) sum_nu R_nu,Y(F)
      = (3/4)c_Y,N b0,N,delta integral sum_i partial_1i partial_2i F(X,X)dX
          + O_{P,F}(M(beta^-1/16+a²)).                           (S1)

Thus this exact physically normalized local contact prescription has an arbitrary rotation defect with this rate, rotating the scalar test in an embedded chart with the same scalar gauge species at the paired contact. There is no independent spectator-coordinate rotation here. Coefficients are fixed-P, not claimed uniform in the outer physical volume.

## Absolute root-average comparison

Use the actual site-diagonal positive AP lift G=(D+H_lift)^-1 with good gap and uniform weighted site-block bound (B2), plus the regularization nuclear estimate (B3) from subpole_bare_scalar_angles.md. Define d_nu,h(U;y)=(1/2) tr[G_{y+h,y}(B_nu^-1)_{y,y+h}] under this positive comparison; actual spin signs cancel between the two factor endpoints. We establish

    a⁴ sum_y sum_{h tangent} (1+|h|_1^4)
       E_lift |d_nu,h(U;y)−d^0_nu,h| <= C_P beta^-1/16.          (S2)

Expand B_nu^-1 in actual signed transported tangential paths of length l, each coefficient 2^-l/(x+3)^(l+1), absolute total at length l equal to q^l/(x+3), q<=q_*<1. Any word displacement has shortest distance <=l. For a fixed word gamma of displacement h let U_gamma(y) be its unitary transported block including spin sign. Nuclear duality bounds

    sum_y |tr[(G−G_delta)_{y+h,y} U_gamma(y)]| <= ||G−G_delta||_1.

Indeed choose the phase of each trace separately and form the unitary site-shift block matrix, then its trace pairing with G−G_delta equals the left-hand nonnegative quantity. This holds for a fixed gauge history, including complex phases and gauge-dependent transports. Thus the per-word root-mean regularization error is O(delta+beta/V) by (B3); after geometric path summation including the l^4 weight its bound is unchanged.

For l<=r/4, r=ceil(beta^(5/64)), align all links in the radius-r cube by coordinate lex tree transport as in the earlier proof, and trivialize the local AP spin sign by sitewise scalar signs. The local frame can be continued outside arbitrarily; the endpoints and all short paths are in the chart. For e_y a constant times the sum of plaquette chords in that cube the transported path differs from the identity by <=l e_y, and E_lift e_y<=C r^4/sqrt(beta). This uses the actual absolute AP mean plaque energy and the strict-subpole rare lifted comparison; no tiling translation invariance is assumed. The two-endpoint local Hermitian-dilation resolvent argument (B4), with endpoint separation <=r/4, bounds the aligned regularized inverse block error by C delta^-2(e_y+beta^-1+exp(-c delta r)); moving the transport to identity costs <=delta^-1 l e_y by the bounded regularized resolvent norm. Multiplying by l^4 q^l and summing gives O(beta^-1/16) by the same exponent choices. The l>r/4 terms use the actual uniform unregularized lifted site block bound and flat regularized inverse <=delta^-1; their polynomially weighted geometric tail vanishes faster than this rate. This proves (S2), with total root measure a⁴V=P⁴ explicitly paid. There is no omission of long paths, no pointwise unregularized low-mode estimate, and no assumed independence of Y and the fermion.

## Original marked law and local expansion

On the common good G the lift inverse is the original, with relative vacuum normalization difference O(exp(-c beta²)). Off G never divide by Pfaffian: use the original undivided first comass F1 <= (beta/c)M_beta and its exceptional integral <=C exp(-c beta²)Z. Each path block rank <=12 and trace-norm cost geometric in path length. The mixed bracket has bound C a²|h|²||F||C2, and the extra physical mark factor a² exactly pays the a^-4 site count. Consequently original-vs-lift difference of R_nu,Y is superalgebraically small, with exceptional bound C_{P,F} M beta exp(-c beta²), plus the same bounded lift exceptional and normalization terms. This is the original signed derivative including possible zero modes. For the gauge-only Y mark original signed translation invariance gives c_Y,N; normalized positive lift expectation differs uniformly by O(M exp(-c beta²)) using good agreement and both rare bad weights, even for beta-dependent Y.

Thus using (S2) with the actual bounded pair multiplier and mixed difference, replace d(U;y) by d0(h) with error C_{P,F} M beta^-1/16. Then replace E_lift Y(y,y+h) by c_Y,N with superpolynomial error. The flat P4 tensor is even in h and hypercubic in its tangential coordinates, so its second moment tensor is b0,N,delta(I−e_nu e_nu^T). Its second and fourth weighted moments are uniformly bounded: the flat scalar Fourier trace f_delta below is <=3, and B path weights sum geometrically. The paired h,−h Taylor proof and C4 quadrature of subpole_average_contact apply with no divergent diagonal (already removed as an operator). Thus R_nu,Y=c_Y,N b0,N,delta times integral of sum tangent_i partial_1i partial_2i F plus O_{P,F}(M(beta^-1/16+a²)). Average normals to obtain S1. In particular we did NOT replace the divergent diagonal contact by the flat coefficient, which would cost a^-2. Arbitrary independent spectator positions have their own angular functionals, not covered by this conclusion.

## A genuinely nonzero finite coefficient

For tangential i ignore paths of length >=N/2: their second weighted tail times delta^-1 is superalgebraically small; otherwise shortest h is the actual displacement. In flat P4 Fourier variables let w_j=1−cos p_j, W=sum_j w_j, f_delta(p)=6W/(W²+sum_j sin² p_j+delta²), b_x(p)=(x+sum_{j≠nu}w_j)^-1. The half-trace f_delta has uniform bound 3, including zero mode under regularization, by W²+sum sin²>=2W. Fourier and displacement squared path moment give

    b0,N,delta=(1/(2N⁴)) sum_p f_delta(p)(−partial_i² b_x(p))
                 + O(delta^-1 poly(N) q_*^(N/2)).

The smooth x-dependent derivative converges uniformly at x→1, and f_delta→f0 uniformly off an arbitrarily small ball at zero. The bounded contribution near the ball costs O(epsilon⁴+N^-4), so the limit b_infty=(1/2) integral f0(−partial_i² b_1) dp/(2pi)^4 exists. Use S=sum_{j≠i}w_j, C=sum_{j<k;j,k≠i}w_jw_k, D=W²+sum sin²=2[(1+S)w_i+S+C]. Derivative

    partial_{w_i}(W/D)=(C−S²)/(2[(1+S)w_i+S+C]²) <0 for S>0,

since C<=S²/2. This ratio is uniformly bounded away from its removable measure-zero issue at p=0: denominator term >=W²≥S². Both partial_i f0 and partial_i b_1=−sin p_i/(1+sum_tangent w)^2 have same sign where sin p_i≠0 and S>0. Integration by parts on the torus, excising a ball at zero (boundary O(epsilon³) because f0 bounded), gives b_infty=(1/2) integral (partial_i f0)(partial_i b_1)>0, since integrand nonnegative and strictly positive on an open set.

Take Y_y=(1/24) sum_{i<j,sigma,tau=±} exp(-beta |Im U_{y;sigma i,tau j}|²), summing signed based unit plaquette loops. It is a bounded proper-hypercubic scalar, translation covariant and independent of normal. Its finite roster of rescaled imaginary plaquettes is a bounded Lipschitz test with actual original absolute AP convergence to three Maxwell colors by [full_absolute_curvature_law.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md). The strict-subpole absolute-vs-original comparison transfers this bounded test to the original signed expectation, so c_Y,N→y_infty in (0,1). Each plaquette Gaussian has positive variance from the nonzero curl-projector diagonal (trace 3/6 by hypercubic symmetry), and the exponential test is positive and not identically one; the spectator is nonconstant on Gaussian support. Therefore (S1) tends to the nonzero distribution (3/4)y_infty b_infty times the trace mixed derivative integral. For example F(X,Z)=phi(X) rho(Z−X)|Z−X|² with rho=1 near zero and nonzero integral phi gives −8 integral phi. Use supports in an embedded chart.

The result is an actual finite, nonzero physically scaled intrinsic LOCAL contact with a prescribed paired gauge-scalar weighting and no a^-2 residual; no ordinary renormalized a^-3 mass-pair correlation, arbitrary third derivative, cyclic covariance, selected critical trajectory, volume-uniform numerical counterterm matching or complete D06 follows.
