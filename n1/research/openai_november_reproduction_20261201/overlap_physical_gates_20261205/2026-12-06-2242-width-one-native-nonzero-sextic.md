# B08.5: native width-one Born cancellation and nonzero conditional sextic

Use the genuine width-one massless AP regular chart, with the original \(U\)-independent width-one source/contact and true Wilson–Haar Pfaffian average. Write \(S_0=D_0^{-1}\), \(V_a=\partial_aD|_0\), \(V_{ab}=\partial_a\partial_bD|_0\). Exact Gaussian source completion gives
\[
 q_\theta(\xi)=-\tfrac12\,\xi^T C D_0(S_\theta-S_0)D_0\xi.
\]
Here \(S_\theta=D_\theta^{-1}\) exists throughout the small regular chart. In particular \(q_a=\xi^T C V_a\xi/2\) and \(q_{ab}=\xi^TC(V_{ab}-V_a S_0V_b-V_b S_0V_a)\xi/2\). Keep the physical width-one contact; it factors with the free Gaussian, not inside this difference. Let \(h_a=(M_{\!W}^{-1})_{ab}q_b\), where \(M_{\!W}\) is the Wilson action Hessian in chart coordinates (distinct from the free overlap kernel mass M).

In the 22:12 Legendre formula \(T_0=-(CD_0)^{-1}\) is skew. The free gradient of the leading quartic is \(\sum_a h_a C V_a\xi\); since \(C V_a\) is skew the complete stationary Legendre contraction is
\[
 \tfrac12 h_a h_b\,\xi^T C V_a S_0 V_b\xi .
\]
It cancels exactly the symmetric Born terms in \(\frac12 q_{ab}h_a h_b\), including their full long-range inverse. For every such fixed width-one chart the leading sextic therefore reduces to the actual native second derivative plus the cubic Wilson action jet:
\[
 \beta^2\Gamma_6
  =\tfrac14 h_a h_b\,\xi^T C V_{ab}\xi
      -\tfrac16 H_{abc}h_a h_b h_c+O_\omega(r^6/\beta).
\]
This cancellation is at fixed finite AP cutoff and only uses the true width-one source convention. It neither assumes a commutative gauge derivative nor drops one half of the anticommuting source contraction.

**One-link nonvanishing.** Vary one spatial link in direction \(\mu\) in the original symmetric chart with identity AP exterior. The Wilson action \(6[1-\cos(|\theta|/2)]\) has \(H_{abc}=0\) and \(M_{\!W}=(3/2)I\). Use \(T_a=-i\sigma_a/2\). Point inversion about the midpoint of that link sends \(\theta\to-\theta\) and conjugates the spin by \(\gamma_5\). Thus the joint zero-momentum compression of \(V_{33}\) commutes with \(\gamma_5\). All compressions below refer to the exponentially localized kernels on flat infinite exterior, equivalently the uniform \(N\to\infty\) limit of the bounded unnormalized AP cosine tests centered on the link. They do not assume a finite AP zero mode. The gapped Wilson sign divided differences give kernels with exponential bilateral anchors and smooth Fourier vertices, so these finite AP limits have \(O(N^{-1})\) error (the finite versus infinite gapped vertex itself has exponentially small weighted tails).

Differentiate the exact overlap Ginsparg–Wilson identity \(\{D,\gamma_5\}=2D\gamma_5 D\) twice in \(\theta_3\) and compress to the two external zero momenta. Both terms with exterior \(D_0(0)\) vanish. Combining midpoint inversion and \(\gamma_5\)-Hermiticity gives
\[
 V_{33}(0,0)=2 (V_3 V_3^\dagger)(0,0).
\]
This is positive definite in each real color 1 or 2 spin block: the right side is the momentum integral of \(2V_3(0,p)V_3(0,p)^\dagger\), and the vertex at \(p=0\) acts invertibly on that spin block into the other charged real color by the literal \(\gamma_\mu\operatorname{ad}(T_3)/(2M)\) calculation. Positivity is strict on a small momentum neighborhood by continuity. Invariance under the \(T_3\) subgroup and color reflection that sends \(T_3\to -T_3\) makes the second derivative color-diagonal and equal on colors 1 and 2. Denote the spin block by A. The bilinear C A is invertible and skew (also from native Majorana skewness and the real constant test). No rank from a Pfaffian branch or a numerical eigenvalue is needed.

Choose a basis \(u_1,u_2,u_3,u_4\) of color-1 spinors with \(u_1^T C A u_2=1\). Choose color-2 test spinors dual to \(u_3,u_4\) in the \(C\gamma_\mu\) cross-pairing and annihilating \(u_1,u_2\) there. Put the four color-1 generators \(\zeta_1,\ldots,\zeta_4\) and the two color-2 generators \(\chi_1,\chi_2\) on these spinors with the same AP cosine. The coefficients are bounded uniformly. At zero only \(q_3\) survives the color test, with \(q_3\to-(\zeta_3\chi_1+\zeta_4\chi_2)/(2M)\). Its square is \(-\zeta_3\zeta_4\chi_1\chi_2/(2M^2)\). In \(\xi^T C V_{33}\xi\) the term that can complete this to the six-variable monomial is precisely \(2\zeta_1\zeta_2\); color-2 terms repeat an existing generator. Thus for the exact true conditional Legendre sextic,
\[
 [\zeta_1\zeta_2\zeta_3\zeta_4\chi_1\chi_2]\;\beta^2\Gamma_6
   =-\frac1{9M^2}+O(N^{-1}+\beta^{-1}).
\]
The explicit normalization of the spinors is essential for the displayed number. This is a genuine nonzero native conditional sextic coefficient for large cutoff on \(\beta=4\log N\). It says nothing about a prescribed unnormalized monomial, other widths, the unconditioned theory, or a scoring gate.

Independent audit verified the exact Born cancellation, midpoint inversion and GW positive spin block, explicit color symmetry, and the final Grassmann sign and normalization.