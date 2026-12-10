# R120: the original Wilson electric log has an angular Lévy density with an explicit scaled jump moment

D06 / Issue #300 / PR #303; original Wilson–Majorana only, human operator Renko6626, native Dot root, independent native AI review requested. Input PR head 14d627ab34a6fa5379a6ba8eabb90cd403a20521; main 30547abd7e244914dc7db866fa854e93794b83bb; frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Same retained finite source calendar, no Codex. Uses actual R115 trace_dtn_kernel115 and independently reviewed R119 electric_bernstein119. This supplies NEW explicit angular generator moment constants for the genuinely nonpolynomial original electric conjugation; does not bound its exponential in the J-dressed site norm.

## 1. Actual angular log generator, not a heat approximation

On a single physical stored link SU(2), write R for spin Casimir j(j+1), lambda=4R, and f_beta(lambda)=-log[k(lambda,beta)/k(0,beta)] with k(lambda,b)=2 I_{sqrt(1+lambda)}(b)/b. Use left shifts R_g (or all right shifts consistently). Set u=2 sin(theta/2) for the SU(2) angle theta in [0,pi]. For every fixed spin the exact R119 radial integral is
```
f_beta(4R) = integral_beta^infty (b_R(b)-b_0(b)) db.
```
Here b_R(b) is the actual massive radius-b ball DtN acting on the original stored link, not a cutoff approximation. R115 gives its positive symmetric central kernel k_b(g), a paired second difference, with
```
k_b(g) <= C b^-1 u^-4                  (bu<=1),
k_b(g) <= C_eps b^3 exp(-(1-eps)bu)     (bu>=1).
```
Consequently define the positive central (possibly infinite at the identity) density
```
v_beta(g) = integral_beta^infty k_b(g) db.
```
For 0<u<=1/beta, split at 1/u: the first integral gives u^-4 log(1/(beta u)), the other gives at most C_eps u^-4 by x=bu. For u>=1/beta, integration of b^3 exp(-a b u), a=1-eps, gives exactly exp(-a beta u)[beta^3/(au)+3beta^2/(au)^2+6beta/(au)^3+6/(au)^4]. Thus
```
v_beta(g) <= C_eps u^-4 (1+log(1/(beta u)))   (beta u<=1),
v_beta(g) <= C_eps beta^3/u exp(-a beta u)     (beta u>=1).
```
Normalized radial Haar measure is (2/pi) sin^2(theta)dtheta=(2/pi) u^2 sqrt(1-u^2/4)du. Therefore the density multiplied by u^2 is integrable, uniformly O(1/beta). For smooth f the inversion-paired shift (2I-R_g-R_{g^-1})f is O_f(theta^2), and theta/u<=pi/2. Fubini with precisely this paired difference proves on smooth finite spin core
```
F_beta = f_beta(4R) = integral v_beta(g) [I-(R_g+R_g^-1)/2] dg.
```
Schur angular averaging or R115's spectral identity gives the same multiplier on every spin. There is no first-absolute-moment claim (such a bound does not follow from the near singularity), nor inverse positivity. The logarithm of the **actual normalized original** electric kernel is -F_beta. This is the direct actual angular analogue of the independently established R119 radial Bernstein integral; it makes no radial high-rate spectral approximation.

The far angular part of the LOG generator, e.g. u>.40, is bounded on the entire raw one-link space with norm <=2 integral v_beta(g) dg over that region = O(poly beta exp(-.396 beta)), using eps=.01. Both pieces are nonnegative selfadjoint central operators on spin blocks. Let D=exp(-F_far),  e^-epsilon_beta <= D <=1 uniformly in *all* spins (unlike an additive K approximation). K=K_near D, up to the same original scalar convention. Here K_near is precisely a positive angular convolution semigroup kernel (finite jump truncations have positive compound-Poisson convolution and converge on all spins plus L2; weak compact probability limit follows from compactness and Peter-Weyl). On m=O(beta) retained links D is the product. Apply R119 electric_bernstein119 section 6's exact midpoint algebra and original R118 weighted Abel with raw a-DaD^-1 bounded <=C m epsilon_beta ||a|| and the identical bandwidth, support and adjoints. This pays the actual original-X midpoint replacement squared by poly beta N^-3.168 at beta=4 log N, W>=c/N, in the retained class. The original literal residual/collision/contact bookkeeping is kept from R118/R119 without alteration; this is not a new literal contact theorem for the K_near surrogate. Does **not** change the thermal X, signed denominator, original source, or any acceptance. An individual angular cut does not constrain the accumulated jump angle of exp(ad F_near).

## 2. Scaled angular Lévy mass and its exact limit

Define the finite positive one-dimensional measure M_beta as the push-forward of beta u^2 v_beta(g)dg under z=beta u in [0,2beta]. In particular
```
M_beta([0,infty)) = 2 beta f_beta(3)  -> 3.
```
This identity is exact: the normalized fundamental character is cos(theta), u^2=2(1-cos theta), and its angular eigenvalue is 3. The limit uses R119 f_beta'(0)=(1/2+o(1))/beta and -f_beta''(0)=O(beta^-3); the latter also bounds the second derivative in absolute value at positive lambda by its Bernstein integral. The estimates in section 1 imply, for every eps>0,
```
M_beta(dz) <= C_eps (1+log(1/z)) dz   (0<z<=1),
M_beta(dz) <= C_eps z^3 e^{-(1-eps)z} dz  (z>=1).
```
Thus tightness, uniformly no atom near zero, and uniform integrability against e^{qz} times every fixed polynomial for q<1. The limit can be identified exactly without interchanging an oscillatory asymptotic Green bound and a spin sum.

Take p>0 fixed and integers n_beta>=1 with n_beta/beta -> p, lambda=n_beta^2-1 (actual spin j=(n_beta-1)/2). The real positive Bessel integral, for nu=n_beta, is
```
I_nu(beta) = (beta/2)^nu / (sqrt(pi) Gamma(nu+1/2))
             * integral_{-1}^1 exp(beta t) (1-t^2)^{nu-1/2} dt.
```
Stirling and the elementary Laplace upper/lower bounds give beta^-1 log I_nu(beta) -> p(1-log(2p)) + max_{-1<t<1}[t+p log(1-t^2)]. To check Laplace bounds with the varying coefficient, for p>0 the coefficients (nu-1/2)/beta stay >=p/2 eventually, forcing both tails near |t|=1 uniformly below the interior supremum; on a fixed interior compact interval they converge uniformly, and an interval about the maximum gives the lower bound. The maximizer is t=sqrt(1+p^2)-p, satisfying 1-t^2=2pt; derivative sign and strict concavity make it unique. Thus the limit is sqrt(1+p^2)-p asinh p. Since beta^-1 log I_1(beta)->1 by the fixed-order real asymptotic already used in R119, the actual lattice-spin log limit is
```
beta^-1 f_beta(n_beta^2-1) -> F(p)=1-sqrt(1+p^2)+p asinh p
                           = integral_1^infty [sqrt(1+p^2/y^2)-1] dy.
```
The last identity follows by differentiating in p (dominated by const/y^2 on any compact p interval), yielding integral_1^infty p/(y sqrt(y^2+p^2))dy=asinh p, and both sides vanish at zero.

The normalized spin-j character is phi_n(theta)=sin(n theta)/(n sin theta), continuously extended at endpoints. From section 1,
```
beta^-1 f_beta(n_beta^2-1)
 = integral [1-phi_{n_beta}(2 asin(z/(2beta)))]/z^2  M_beta(dz).
```
On compact positive z this integrand tends uniformly to [1-sinc(pz)]/z^2 (sinc x=sin(x)/x). It is uniformly bounded by C(n_beta/beta)^2, using the normalized character as the mean of cos((n-1-2k)theta) for k=0,...,n-1 and 1-cos x<=x^2/2; theta<=pi u/2. The density bound above removes z near zero and large z uniformly. For any weak subsequential limit M we obtain
```
F(p) = integral [1-sinc(pz)] z^-2 M(dz), p>=0.
```
This determines M: distribute its radial mass uniformly on the sphere of radius z in R^3 to form a finite measure. The 3D Laplacian in p of the last identity is its ordinary Fourier transform, because [1-sinc] is the angular average of 1-cos(p dot x), and taking each second derivative of (1-cos)/z^2 is bounded by 1 under M; first derivative is controlled locally by |p|. Hence the transform is F''(p)+2F'(p)/p=(1+p^2)^-1/2+2 asinh(p)/p, with value 3 at p=0. Finite measure Fourier uniqueness identifies every subsequence, so M_beta converges weakly to this M. One can prove uniqueness by Gaussian smoothing and inversion for the resulting L1 smooth densities if desired.

An explicit positive density follows from the heat representation of the square root, obtained by differentiating the convergent integral (or the gamma function):
```
F(p)= integral_0^infty (1-e^{-s p^2}) E1(s)/(4 sqrt(pi) s^(3/2)) ds,
E1(s)= integral_s^infty e^{-v} dv/v.
```
Indeed sqrt(1+p^2/y^2)-1 = (1/(2y sqrt(pi))) integral_0^infty (1-e^{-s p^2}) e^{-y^2s} s^(-3/2)ds; integrate y>=1 by Tonelli. The normalized radial R^3 Gaussian of variance 2s per coordinate has Fourier transform e^{-s p^2}. Multiplying its radial density 4*pi*z^2(4*pi*s)^(-3/2)e^{-z^2/(4s)} by z^2 yields
```
M(dz) = z^4/(8*pi) [integral_0^infty s^-3 e^{-z^2/(4s)} E1(s) ds] dz.
```
The total mass is 3 (use trace variance 6s, integrate E1 by Tonelli); this is a limit of the actual original angular density and not a replacement model for physical gauge configurations. Exponential moments below q=1 follow from the uniform densities in section 1, independently of this explicit formula.

## 3. Exact moment constants and relevance for repeated-edge exponentiation

Expand F''(p)=(1+p^2)^(-1/2) at 0. Since M has an exponential moment at every q<1, the power expansion under the sinc integral is justified for |p|<1 (dominated by exp(qz) with |p|<q<1). Matching coefficients gives exactly
```
integral z^(2m) M(dz) = (2m+3)(2m)! binom(2m,m)/4^m   (m>=0).
```
The first three are 3, 5 and 63. Consequently by nonnegative series and the binomial generating series,
```
integral cosh(qz) M(dz) = (3-2q^2)/(1-q^2)^(3/2), 0<=q<1.
```
The above uniform tail bounds prove convergence of all these scaled angular moment functions. Since (theta/u)^2<=pi^2/4 and tends to one at fixed z, the same limit holds for beta integral theta^2 cosh(q beta u) v_beta dg. Also e^{qz}<=2 cosh(qz). In particular q=.91 gives an **eventual explicit** bound beta integral theta^2 exp(.91 beta u) v_beta dg <39 (because 2(3-2 q^2)/(1-q^2)^(3/2)<38; check square by exact rationals), as opposed to an unquantified kernel constant. With q=.95 use bound <81, yielding for n>=1 actual angular product **unweighted by the derivative coefficients**
```
integral_{sum u_i>.43} product_i [theta_i^2 v_beta(g_i) dg_i]
   <= e^(-.4085 beta) (81/beta)^n .
```
Every integral here uses independent *auxiliary angular integration variables*, never independent physical link states. For q=.95, 2(3-2 q^2)/(1-q^2)^(3/2)<80. The eventual bounds hold for all sufficiently large beta independent of n. An alternative sharper limit for a single real quadratic weight at fixed u<=.43 is beta integral theta^2 exp(2(1.01)^2 beta u^2) v_beta dg ->3, since the exponential is bounded by exp(.88 beta u), tends to 1 at fixed z, and the truncated complement goes to zero with the same exponential tail domination.

These are actual exact coefficients/weighted angular budgets for pairing the log generator in the finite iterated commutator of a raw word. In particular pairing a representation difference with an odd shift adds theta^2; the above integral determines the constant attached to that angular factor. They do **not** yet control repeated finite differences of an entire noncommuting path, the factorial remainder of exp(ad F), its J-dressed two-orientation site norm, or the mixed separated commutator row. One cannot turn the joint far angle integral into a physical N^-3 tail before the actual repeated-degree and midpoint prices are established. This result isolates exactly the angular measure ingredient and its constants. No H3, Ward, tuned continuum, D10 or D06 completion; no score or G change.

Finite Lean and exact Python replay below concern angular Jacobian polynomial algebra, stationary saddle relation, second-difference/character polynomial identities, formal moment coefficients and rational price margins. The PDE, analytic limit and physical midpoint argument are NOT claimed fully Lean formalized.

Author actual replay: native Lean 4.36/mathlib, lake env lean -t0 -DwarningAsError=true AngularLevy120.lean, exit 0; eleven printed finite declarations with only standard propext, Classical.choice, Quot.sound or fewer (no sorryAx). python3 -I -B verify_angular_levy120.py, exit 0: 147 exact SU(2) character controls, 70 moment coefficient identities, 431 quadratic margins, 24 noncommutative pairings, physical prices checked. Independent source and analytic scope review pending.
