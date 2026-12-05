# Full-law cubic one-link resonance exclusion at a fixed matched Wilson mass

This bound is on the complete original \(SU(2)\) Wilson–Pfaffian law at the **same fixed physically matched mass** and prescribed \(\beta_N=4\log N\), rather than a different mass for favorable configurations. It gives a quantitative obstruction for resonances that are transversely visible on a genuine one-link gauge-coordinate analytic crossing. It uses no frozen-family hypothesis and respects the original signed complement; the long-time current is still the physical one, and we only bound the specified resonant contribution.

## Exact Haar circle and bounded-degree full Pfaffian

Choose one genuine fundamental link and one circle subgroup, possibly depending measurably on other links but not on the coordinate inside this link's Haar fiber. Under raw Haar, disintegrate over the other links and the \(SU(2)/U(1)\) coset datum of the chosen link. In a section the remaining coordinate is a genuine uniform circle, \(U(\theta)=U_0\exp(\theta t)\), \(\theta\) of period \(2\pi\) after normalizing the fundamental generator \(t\). Only that link is changing. The positive conditional absolute measure is exactly
\[
 d\nu_{\rm abs}(\theta)=\frac{e^{-\beta S(\theta)}|p(\theta)|\,d\theta}
                              {\int_0^{2\pi}e^{-\beta S(u)}|p(u)|\,du}.
\]
Here \(S\) is the actual sum of incident fundamental Wilson plaquette action terms (any exterior scalar cancels), and \(p\) the entire original oriented Wilson–Majorana Pfaffian. The finite bound \(\sup|S''|\le C\) follows directly from changing one fundamental unitary in a fixed number of elementary plaquettes. The real trigonometric polynomial \(p\) has degree uniformly at most \(D=48\): the two spin-color endpoints give at most 24 touched skew rows, each link-dependent Pfaffian pair meets one such row, and every adjoint link matrix has frequencies at most two in the normalized fundamental rotation. These are the actual full Pfaffian coefficients, not a finite mode replacement. Conditional fibers with \(p\equiv0\) carry no absolute probability. When the ambient Pfaffian is positive this is the exact target law; in the signed case the global conversion is the actual \(Z_{\rm abs}/Z\), not a surrogate factor.

Suppose the analytic function \(p\) has a conjugate pair of zeros \(a\pm i b\) in this complex-angle coordinate (count a double real root when \(b=0\)), with \(a\) understood modulo the real circle. Exact Laurent polynomial division gives
\[
 p(\theta)=f_{a,b}(\theta)q(\theta),\qquad
 f_{a,b}(\theta)=2\cosh b-2\cos(\theta-a).
\]
Indeed multiply by \(z^D\), \(z=e^{i\theta}\), and divide by the two zeros \(z=e^{ia\mp b}\). The quotient \(q\) is a real trigonometric polynomial of degree at most \(D-1\), with removable values at real zeros. The factor is nonnegative on the original real Haar circle. This exact factorization is why the full physical density supplies two powers beyond a mere distance-to-crossing count.

## Uniform cubic small ball with the exact Wilson weight

Let \(r=c(1+\beta)^{-1/2}\) with a fixed sufficiently small \(c>0\), and \(0<\delta\le r/8,\ |b|\le\delta\). For a real \(\theta_0\) at circle distance \(\le\delta\) from \(a\), \(f_{a,b}(\theta_0)\le C((\theta_0-a)^2+b^2)\). Choose the half direction \(s\in\{-1,+1\}\) where \(sS'(\theta_0)\le0\), and the arc \(\theta=\theta_0+s t,\ r/2\le t\le r\). Its Wilson exponent satisfies \(S(\theta)\le S(\theta_0)+Cr^2\), so \(e^{-\beta S(\theta)}\ge c'e^{-\beta S(\theta_0)}\). Throughout that annular arc the distance from \(a\) is at least \(3r/8\) and \(\le 2r\), hence \(f_{a,b}\ge c''r^2\).

A fixed-degree trigonometric polynomial \(q\) satisfies
\[
 \int_{r/2}^r |q(\theta_0+s t)|\,dt\ \ge c_D r\, |q(\theta_0)|.
\]
Use coordinate \(u=\tan(t/2)\), in which numerator degree is at most \(2D\) and denominator \((1+u^2)^D\), and use ordinary finite-dimensional polynomial \(L^1\) norm equivalence for evaluation at zero on a comparable normalized interval bounded away from zero. Uniform comparability of Jacobian, denominator and scaled interval endpoints for small \(r\) makes this independent of all coefficients, exterior, volume and \(m\). Combining these inequalities for the actual denominator gives at \(\theta_0\) a density at most \(C((\theta_0-a)^2+b^2)/r^3\); at a quotient zero it is zero directly. Integrating and using the number of pairs of zeros bounded by the fixed degree,
\[
 \boxed{\quad
 \nu_{\rm abs}\{\exists\, a\pm ib\text{ actual full-Pf conjugate pair}:
    |\theta-a|_{\mathbb T}\le\delta,\ |b|\le\delta\}
 \le C\min\{1,((1+\beta)^{1/2}\delta)^3\}.
 \quad}
\]
The bound for \(\delta>r/8\) follows by increasing the universal constant. It controls the actual conditional law even when \(q\) has other zeros, wildly varying coefficients, and no lower physical vacuum margin at the center. No derivative of a conditional normalized sampling density was assumed. A similar proof for a simple real Pf zero uses one power of the actual circular root factor and gives the weaker quadratic bound; no such case is silently treated as cubic.

## From a real native resonance to a covered Pfaffian zero pair

Here is an explicit sufficient analytic condition on a genuine resonance patch at fixed physical \(m,\beta_N\). Suppose the exact four-mode skew Schur matrix of the original \(M(\theta)\), with complement invertible and orientation/coordinate prefactor analytic nonzero, extends holomorphically to the disk \(|z-a|\le3\epsilon/v\) and has
\[
 A(z)=v(z-a)J+\epsilon K+R(z),\qquad
 \|R(z)\|\le\eta\epsilon,\qquad 0<\eta\le 1/32,\quad v>0,
\]
where \(J,K\) are the same skew anticommuting self-dual complex structures giving \(\operatorname{Pf}(v(z-a)J+\epsilon K)=v^2(z-a)^2+\epsilon^2\). The operator norm is the complex Euclidean matrix norm. Assume this is the actual conditional fiber chart, not an extrapolation from fit points or a modification of the links' action. Reality of \(p\) on the real circle is inherited from the original oriented Pfaffian.

On each circle of radius \(\epsilon/(2v)\) about \(a\pm i\epsilon/v\), the reference Pf modulus is at least \((3/4)\epsilon^2\). The literal quadratic Pf formula in four dimensions bounds the remainder by \(6\|A_0\|\|R\|+3\|R\|^2\le(15\eta+3\eta^2)\epsilon^2 < (3/4)\epsilon^2\), because \(\|A_0\|\le(5/2)\epsilon\) there. Rouché thus places one exact root in each disk. The full Pf inherits both through its genuine analytic nonzero complementary factor. They are conjugate, with real parts within \(\epsilon/(2v)\) of \(a\) and imaginary magnitude at most \(3\epsilon/(2v)\). Hence the whole real resonance window \(|\theta-a|\le d\epsilon/v,\ d\ge1\), is in the small-ball event with \(\delta=(d+1/2)\epsilon/v\). Even if the exact usable chart is selected separately on different exterior fibers or at different candidate configurations, a fixed fiber has only the actual bounded number of roots; the probability union above already accounts for their selection. If the real data only exhibit a low singular value with no complex analytic control and speed, do **not** infer a nearby zero pair or apply this criterion.

For resonance events certified in this way on any of \(M\) specified gauge-coordinate fibers with common amplitude scale \(\epsilon\) and speed lower bound \(v_*\), the original full absolute probability is at most
\[
 p_E\le C M\,\min\{1,((1+\beta_N)^{1/2}\epsilon/v_*)^3\}.
\]
The statement applies at every preassigned physical mass with the stipulated chart tests; it also integrates over a prescribed admissible scale history with its actual normalization, without optimizing a separate bare mass for each endpoint. A union over \(O(N^4)\) unconstrained pivot choices can exhaust the bound and must not be described as suppression. This supplies a sharp screen for bounded families of genuinely gauge-transverse simple avoided crossings carrying any finite-rank current. On a positive chart and bounded same-mark norms, if the selected resonant inverse is at most \(C/\epsilon\) on its event, the **absolute** contribution is already at most \(C M(1+\beta_N)^{3/2}\epsilon^2/v_*^3\); if the invariant physical finite-rank clock budget applies it supplies its additional clock-volume factor. Neither bound places any sign on the actual complementary signed contribution.

An extended physical eigenmode may move extremely slowly under a single local gauge pivot. Its actual native \(H=\gamma_5D\) eigenvalue slope under that angular perturbation is bounded by \(C\|1_{\mathrm{ends}(e)}\psi\|^2\) by Feynman–Hellmann and finite hopping support; in canonical fixed-block skew variables \(A'=V^\top M'V\) likewise sees the true endpoint restriction. Thus \(v_*\) is a genuine nontrivial spectral input and a failure of it is a legitimate escape, not evidence of lack of resonance. The result excludes some local-pivot explanations but not a broad coherent/near-insensitive ambient resonance population, smaller genuine physical eigenvalues in the unmatched complement, a different source normalization, or signed-law amplification from a separately established large total-variation ratio. No ambient X2/score claim.

## Exact pole test in a literal one-link runner

The cubic probability proof needs the verified zero pair of the actual full Pfaffian, not necessarily the sufficient Rouché normal-form construction. In particular one can reconstruct the actual circle polynomial at the already chosen physical mass on each tested environment and certify its roots directly. The independent oriented rank-two/Majorana local-link proof gives the sharper bound of quaternion polynomial degree at most four for the full Pfaffian on a single link; center-blindness makes it even under \(\theta\mapsto\theta+\pi\). With that sharp input,
\[
 p(\theta)=a_0+a_c\cos(2\theta)+a_s\sin(2\theta)+b_c\cos(4\theta)+b_s\sin(4\theta),
\]
so \(z^2p\) is an ordinary polynomial of degree at most four in \(z=e^{2i\theta}\), counting the reciprocal-conjugate roots with their actual multiplicities. Five exact distinct \(z\) values determine the coefficients; rational fundamental stereographic angles with parameters \(0,1/8,1/7,1/6,1/5\) provide one fixed exact Vandermonde dictionary. With real Haar exteriors approximate interval evaluation can certify coefficients/roots rather than claiming exact rational exterior values. The root-certification route still cannot certify the physical source overlap, actual local speed, near-real root double multiplicities not observed, or sign of the complement; it simply avoids extrapolating a local real susceptibility to the complex disc.

The companion verifier `check_Wilson_fixed_mass_one_link_resonance_small_ball.mjs` passed 6,353 exact Laurent conjugate-pair, actual angular log-curvature root sum, fundamental adjoint-circle, Rouché-constant and integrated cubic-factor assertions; the thermal favorable-half-annulus comparison is analytical.

## A purely real full-score derivative test forces a nearby nonreal pair

The complex Schur certificate is sufficient but not necessary. At any real angle with nonzero physical Pfaffian set \(\ell(\theta)=\log|p(\theta)|\). Let the actual degree of its real trigonometric polynomial be \(d_0\), and express every nonzero Laurent root as \(z_j=e^{i\zeta_j}\); the ordinary polynomial \(z^{d_0}p\) has exactly \(2d_0\) nonzero roots with multiplicity after using the true degree. The identity \(z-z_j=2i e^{i(\theta+\zeta_j)/2}\sin((\theta-\zeta_j)/2)\) cancels the leading \(z^{-d_0}\) factor in the product. Hence
\[
 \ell''(\theta)=-\frac14\operatorname{Re}\sum_{j=1}^{2d_0}
          \csc^2((\theta-\zeta_j)/2).
\]
Every real-angle root contributes a nonpositive term. If \(\ell''(\theta)\ge K_0^2>0\), some nonreal-angle root must satisfy \(|\sin((\theta-\zeta_j)/2)|^2\le d_0/(2K_0^2)\). For \(\zeta_j=a+ib\) the exact squared modulus is \(\sin^2((\theta-a)/2)+\sinh^2(b/2)\), which gives \(|\theta-a|_{\mathbb T},|b|\le C\sqrt{d_0}/K_0\). Reality supplies its conjugate pair. The earlier bound therefore gives the direct full-law tail
\[
 \nu_{\rm abs}\{\partial_\theta^2\log|p|\ge K_0^2\}
 \le C\min\{1,((1+\beta)^{1/2}/K_0)^3\},
\]
with a uniform constant for the actual degree bound. If computing the measured physical conditional log density instead, its second derivative is \(\ell''-\beta S''\) exactly; a lower threshold \(K_0^2+C\beta\) in the measured density suffices. The normalization is a scalar at the fixed exterior and contributes no angular derivatives. This uses only the **real** actual local equilibrium response and the exact algebra of the full polynomial, not a conjectured complex structure of \(D\).

For example an exact real four-mode Pf factor \(x(\theta)^2+\epsilon^2\) with constant \(\epsilon>0\) adds \(2|x'|^2/\epsilon^2\) to the positive log curvature at \(x=0\). On \(|x|\le\epsilon/2\), its exact curvature is \(2x x''/(x^2+\epsilon^2)+2(x')^2(\epsilon^2-x^2)/(x^2+\epsilon^2)^2\); a speed bound and controlled second derivative keep it \(\gtrsim v^2/\epsilon^2\). If the **actual** remaining log-Pf curvature does not cancel this (can be checked through the full real polynomial itself), the entire real window is small with the same cubic power. A min singular value or transverse current without this measured condition still need not be a local-pivot event. As always, signed normalization requires the actual variation ratio and the uncontrolled complementary signed current is not erased.
Independent audit: conjugate-pair factor, native five-frequency circle projector rank, actual weighted half-annulus, Rouché scope and real curvature tail were checked. This is a conditional test at fixed chosen mass, not evidence of an ambient sign or prevalence.