# Actual target finite normalized heat-operator error without a Pfaffian inverse

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), PR [1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), Step 05 / U05. Human operator Li Botao; OpenAI Dot, 2 January 2027. Exact target head `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`; scientific input `efa38049a1b4191cabece8660b2b4a24063448e4`. Mathematical finite-coefficient and quantitative target normalization bounds, not a proof of `Compared`, not a physical mass gap or a score request.

The target sources are [Step 02](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Step02.lean), [Symmetry](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Symmetry.lean), [Step 03](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Step03.lean), and [literal auxiliary law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ce40323324dbb3897467e97e394b13cbe824d3/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Auxiliary.lean). N is the side of the **mid** lattice. Finitely many all-AP gluino variables, doubled fine gauge links, same fixed admissible smooth cutoff c.

## 1. Undivided full-word error

For complex skew matrices A,B of even size 2k with operator norms at most one, the **standard** Pfaffian (the top coefficient of the Grassmann exponential, not the multiple 2^k k! in Paper.pfaffian) satisfies

    |Pf(A)-Pf(B)| <= e k ||A-B||.                                     (1)

This holds also at singular matrices. Put delta=||B-A||. The cases k=0 and delta=0 are immediate. On the real segment A_t=A+t(B-A), t in [0,1], we have ||A_t||<=1 by convexity. The polynomial p_t(z)=Pf(A_t+z(B-A)) satisfies |p_t(z)|^2=|det(A_t+z(B-A))| <= (1+|z|delta)^(2k), using the singular values. Cauchy's derivative bound with radius 1/(k delta) yields |p_t'(0)|<= k delta (1+1/k)^k <= e k delta. Integrate along the real segment. Every principal compression has norm and difference bounded by those of the full matrices; consequently (1) holds for **all** principal minors simultaneously.

For a Grassmann observable F(U)=sum_I f_I(U) lambda_I in a fixed ordered exterior basis, write K(U)=sum_I |f_I(U)|. The undivided functional B_A(F)=[top] exp(lambda^T A lambda/2) F is a signed sum of complementary Pfaffians. Terms with an odd-size complement give zero. No inverse is used at a Pfaffian zero. For full dimension D=12N^4,

    |B_A(F)|<=K(U),
    |B_A(F)-B_B(F)| <= e(D/2)delta K(U).                              (2)

This is an operator-norm-to-word bound linear in D, not a factorial bound from the permutation expansion. It applies to arbitrary finite ordered reflected products before integration, provided K=sup K(U) on the gauge support is finite (as follows for the finite bounded measurable coefficient condition used by the literal past words).

Take A=C D_overlap, B=C D_heat, with D_heat= (1+gammaFive tanh(u H/2))/2 and **m=0**. Here C is the signed permutation matrix of Paper.Symmetry; its lift is unitary, as is gammaFive. Both matrices have norm <=1. They are skew: the proof of overlap_transpose in that source uses only polynomial interpolation on the Hermitian H spectrum and the identity H^T (gammaFive C)=(gammaFive C)H. Replacing the real interpolated function sign by tanh(u h/2) gives the identical transpose proof. Step 03 puts every nonzero target gauge weight on Regular(fermionLinks U), and Step 02 gives |H|>=1/sqrt(2). Scalar functional calculus therefore gives

    ||A-B|| <= exp(-u/sqrt(2)),                                      (3)

since |sign(h)-tanh(uh/2)|<=2 exp(-u|h|).

With w=wilsonWeight(beta,c), let V=integral w, Z=integral w B_A(1), R=V/|Z|. Step 03 proves Z nonzero with the fixed Pfaffian orientation, and w is nonnegative. Define the *scalar-removed* heat expectation by

    E_B(F) = (integral w B_B(F))/(integral w B_B(1)).

This is **not** auxExpectation, which includes auxWeight. Let E_A be the original expectation, and E=e(D/2) exp(-u/sqrt(2)) R. Equations (2),(3) give absolute numerator and denominator errors divided by |Z| bounded respectively by EK and E. If E<1, the new denominator is nonzero by the triangle inequality, and exact subtraction of the ratios gives

    |E_A(F)-E_B(F)| <= E (K+|E_A(F)|)/(1-E)
                    <= E K(1+R)/(1-E).                              (4)

In particular the error is at most eta>0 for E<=1/2 and 2E K(1+R)<=eta. Thus it suffices to take

    u >= sqrt(2) log max(1, e D R, e D R K(1+R)/eta).                 (5)

For a finite family of words use their maximum K; one heat time works for every member and the vacuum. These estimates apply to the actual fixed target gauge law and all of its marked Berezin coefficients at once. They do not assert positivity of the scalar-removed heat expectation.

## 2. Quantitative bound on R for the literal doubled target

For beta>=0 and fixed IsCutoff c there is a constant C_c independent of beta,N such that

    R <= exp(C_c N^4) (1+beta)^(96 N^4).                              (6)

This improves a tiny ball argument with a nonuniform N-dependent radius. The radial interpolation is adapted from the one-variable argument in [the earlier Craig-regulator proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/massless_partition_bound.md), not a transfer of its fermion operator or its periodic zero-mode calculation. In contrast, our target has all-AP spin, two fine links per mid transporter, and a fixed smooth cutoff.

### The AP starting point

At identity links p_i=(2j_i+1)pi/N, represented in [-pi,pi). Write a=sum_i(1-cos(p_i))-1, b^2=sum_i sin(p_i)^2, h=sqrt(a^2+b^2). The overlap on this momentum has all singular values sigma=sqrt((1+a/h)/2). Its Wilson gap satisfies 1<=h^2<=49 by expansion of the squared symbol.

For a>=0, sigma>=1/sqrt(2). For a<0 each |p_i|<pi/2, and b>=2|p|/pi, using the elementary sine inequality. By h<=7,

    sigma^2=b^2/(2h(h-a)) >= b^2/196,
    sigma >= c_*=1/(7pi) times min(1,|p|).

For r<=pi/N no AP momentum has |p|<r. Otherwise each coordinate has at most 1+Nr/pi<=2Nr/pi such values. Thus

    # {p : |p|<r} <= (2Nr/pi)^4  for r<=1,
    sum_p -log min(1,|p|) = integral_0^infinity # {p : |p|<exp(-s)} ds
                         <= (2N/pi)^4/4.

Each momentum carries four spins and three colors. The standard Pfaffian of C times the free overlap has modulus sqrt(|det D_overlap|), at least exp(-C N^4). No positive spectral threshold in the interacting physical theory was assumed.

### Holomorphic radial lines

Parameterize all positive fine links by U_l=exp(i X_l dot sigma) for three real coordinates per link. On the cube of half-width g chosen below, let v be any ray to its boundary. For complex z, substitute z v_l in each link coordinate. Continue reverse links by their matrix inverses, and adjoint links by their representation exponentials; this reproduces the literal Wilson operator on the real slice. For |z|<=3 and g small, the maximum link deviation is O(g), and the two-link transport deviation O(g). Each Wilson term has bounded incidence and operator norm, so ||H(z)-H(0)||<=C g uniformly in N and the boundary ray. For example, a shifted diagonal link multiplier times a fixed AP translation has operator norm equal to the maximum single link norm, and the same holds for the backward term.

The free H(0) is Hermitian, with spectrum in [-7,-1] union [1,7]. Fix two rectangular contours at distance at least 1/4 from these real intervals. Take g sufficiently small that the perturbation is less than 1/8. Uniform resolvent bounds and a Neumann series on both contours yield the analytic separated-sign operator P_+(H(z))-P_-(H(z)) and a uniform bound on its norm. Here P_+,P_- denote the Riesz projectors. On the real slice this is precisely the spectral sign of the physical H. Consequently the complex overlap D(z) is holomorphic and ||C D(z)||<=C' independent of N. Its skew identity extends by holomorphicity from the real segment where the actual target links are regular. The standard Pfaffian f_v(z) of C D(z), with its one fixed orientation, is holomorphic and bounded by M=exp(C''N^4) on |z|<=3 by the determinant identity. Its value at 0 is common to every ray and satisfies |f_v(0)|>=a_0=exp(-C'''N^4). For z real in [0,1], choose the overall fixed Pf(C) orientation so that it is nonnegative by Step 03 (this has no effect on |Z|); there is no claim of a pointwise uniform lower bound throughout the cube.

The following elementary inequality for a holomorphic f bounded by M on |z|<=3, with |f(0)|>=a>0, is used:

    integral_(1/2)^1 |f(x)| dx >= 2^(-21) a^10 M^(-9).               (7)

Indeed choose the least positive integer n with 2^n>=2M/a, and interpolate at n+1 equally spaced nodes on [1/2,1]. The contour interpolation error at 0 is at most M 2^(-n-1), and the sum of absolute interpolation weights is (4n)^n/n! <= (4e)^n <= (4M/a)^4. The maximum s of |f| on this interval is at least a^5/(512 M^4). Cauchy's inequality gives derivative bound M on [1/2,1]. On an interval of length s/(4M) to one side of a maximum, |f|>=s/2, giving (7). This is the radial inequality mentioned above. Apply (7) to f_v, using its positivity on the real slice, to obtain an integral lower bound exp(-C N^4) on **every** ray. The uniform cube has normalized radial density d_real r^(d_real-1) against its cone probability measure on the boundary, where d_real is the number of real coordinates. On [1/2,1] this density is at least 2^(-d_real). Thus the average Pfaffian on the uniform real cube is at least exp(-C N^4).

### Integrating the actual weight

There are B=4(2N)^4=64 N^4 positive fine links and P=6(2N)^4=96 N^4 positively oriented fine plaquettes, hence d_real=3B. Choose g=g_0/sqrt(1+beta), with g_0 sufficiently small for the complex-strip bound and so that the real plaquettes of the cube all satisfy c(U_p)>=c(1)/2. This is possible by the positive smooth value at identity and by the literal four-link plaquette triangle bound ||U_p-1||<=4 sqrt(3)g. On SU(2), Re Tr U_p/2 = 1-||U_p-1||^2/2, so the Wilson penalty is at most 24 beta g^2 per plaquette. It is bounded independently of beta. Haar density in exponential coordinates is bounded below by a positive constant on the selected fixed small cube. Integrating the nonnegative oriented Pfaffian times these lower bounds over the cube gives

    |Z| >= exp(beta P) (c(1)/2)^P exp(-C N^4) g^(3B).

Here the fixed top-coefficient orientation has modulus one (the free pair matrix is a signed permutation); the standard Pfaffian is precisely the top coefficient in the ordered exterior basis. The actual Step 03 positivity justifies discarding the complement of the cube in the lower bound. On the entire probability Haar domain,

    V <= exp(beta P) (max c)^P

because beta>=0 and ReTr U_p/2<=1. Taking the ratio and absorbing g_0 and the c constants into the exponential proves (6), with **3B/2=96 N^4**.

Together (5),(6) prove that a common scalar-removed heat time of order

    N^4 log(2+beta) + log(2+K) + log(2+1/eta)

suffices for a finite family of full reflected words. This deliberately permits a heat time growing with the cutoff and does not prove the cutoff-first, then retained-heat, comparison of Step 05.

## 3. Scope and remaining comparison

The actual auxiliary law also multiplies w by auxWeight(u,U), and may retune beta, mass and all source readings. The positive scalar is nonconstant even on an exactly flat toron. An arbitrary scalar removal destroys the exact reflection-positivity input. The existing first/final source and normalization estimates are needed to compare the two *fitted* histories with this scalar retained. In particular, the exponential-in-volume R bound above is not a volume-uniform connected source estimate. It cannot be combined with a per-site smallness bound for a local scalar and a triangle inequality to infer a physical continuum comparison. No extra term is silently treated as a Wilson shift.

The prior fixed-regulator mass interpolation in `native_referee_source_packet117_20261230/U05-U08-actual-zero-sea-full-force-marked-undivided-word-interpolation-dec30.md` bounds fixed-cutoff mass variations via finite polynomial coefficients and a positive denominator. The above result differs by giving a direct operator-norm quantitative coefficient bound for the actual sign-to-tanh replacement, and a quantitative in-N and in-beta normalization bound for the literal target. The preceding earlier Craig-regulator radial proof is cited and only its scalar analytic inequality is reused, not its physical law.

`verify.py` checks 2,040 complex skew principal-minor samples, including singular matrices, and numerically checks the free AP lower singular-value and determinant estimates for N=1,...,16. The proofs above use exact inequalities; the finite checks neither verify the unbounded limit nor award a score.
