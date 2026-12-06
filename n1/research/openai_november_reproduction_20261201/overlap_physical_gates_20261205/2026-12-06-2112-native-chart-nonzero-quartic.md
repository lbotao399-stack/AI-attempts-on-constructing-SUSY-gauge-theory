# B08.5: an explicit nonzero native source quartic at fixed width one

Use the 20:42 true normalized regular conditional source identity at \(b=1\). Only a single spatial link in direction \(\mu\) varies, in a fixed small symmetric log-coordinate box \(\theta\in\mathbb R^3\) with identity AP exterior and smooth admitted collar. Normalize \(T_a=-i\sigma_a/2\), so \([T_a,T_b]=\epsilon_{abc}T_c\), and use Wilson plaquette cost \(1-\frac12\operatorname{Tr}U_p\). This one-link chart has exactly six affected plaquettes, so \(S_W(\theta)=6[1-\cos(|\theta|/2)]\) and its Hessian is \(hI,\ h=3/2\). Let M be the free overlap Wilson kernel mass, \(0<M<2\) in conventional lattice units (use the canonical choice \(M=1\) when desired).

At width one, \(M_U=M_0=I\) is the original source map and the exact free-amputated Berezin shift has \(v=\xi\). Differentiating the extra source terms in the 19:12 translation gives exactly
\[
 q_a(\xi)=\tfrac12\xi^T C\,(\partial_aD)_{0}\,\xi.
\]
The linear-in-fine-field term has zero expectation at first order and its second contraction is at least second order in \(\theta\); the original \(\theta\)-independent contact was already factored as part of the free Gaussian. Thus no contact or source-map variation is dropped in this width-one test.

Test the source polynomial with four Grassmann generators, colors \(1,2\) only, and spatial constant AP cosine profile \(f_N(t)=\cos(\pi t/N)\), with time origin at the test link. Choose two constant spinors \(u_1,u_2\) on color 1 and two \(v_1,v_2\) on color 2 so that \(u_i^T(C\gamma_\mu)v_j=\delta_{ij}\); this is possible because \(C\gamma_\mu\) is invertible. Use test field \(f_N(t)[e_1(\zeta_1u_1+\zeta_2u_2)+e_2(\chi_1v_1+\chi_2v_2)]\). Its coefficients are bounded uniformly, so evaluating the anchored exterior errors of 20:42 on it still gives \(O(\beta^{-2})\).

**Actual link vertex.** For the free Hermitian Wilson stencil the one-link derivative between normalized plane waves is \(N^{-4}\) times a spin–color matrix smooth in its two momenta near zero (include the usual base-point phase). The exact gapped Wilson sign resolvent sandwiched between those free waves preserves that form: the end resolvents are finite-dimensional symbols at the two momenta and the sign integral is uniformly convergent. At equal momenta the one-link diagonal times \(N^4\) is exactly the derivative for a homogeneous link shift by summing its translates. At zero momentum the Wilson scalar term has no first derivative; the free overlap Dirac derivative for this homogeneous shift is \(\gamma_\mu\otimes\operatorname{ad}(T_a)/(2M)\). It follows by smoothness that the unnormalized cosine–cosine contraction of the literal one-link derivative is this matrix plus \(O(N^{-1})\): the two factors of \(N^2\) from the unnormalized waves cancel \(N^{-4}\), and the four cosine pairs have weights \(1/4\). This argument uses the AP modes, not a periodic constant zero mode in the actual operator. The color tensor at identity is exactly proportional to \(\operatorname{ad}(T_a)\), so on the chosen two colors \(q_1=q_2=0\). The limit of \(q_3\) is \(-(\zeta_1\chi_1+\zeta_2\chi_2)/(2M)\) with the stated adjoint matrix convention; changing the color orientation changes both signs together.

The 20:42 stationary Legendre identity in the original sign convention gives
\[
 [\zeta_1\zeta_2\chi_1\chi_2]\,\beta\Gamma_4
   =-\frac{1}{4M^2h}+O(N^{-1}+\beta^{-1})
   =-\frac1{6M^2}+O(N^{-1}+\beta^{-1}).
\]
Indeed \((\zeta_1\chi_1+\zeta_2\chi_2)^2=-2\zeta_1\zeta_2\chi_1\chi_2\). This is genuine nonzero connected native Legendre interaction on the original positive conditional single-link law at \(\beta=4\log N\) for sufficiently large N, not a formal nonvanishing of an undressed coefficient. The test is a bounded delocalized evaluation of an anchored coefficient polynomial; the conclusion also proves that polynomial is not identically zero, without asserting a prescribed local-monomial coefficient. It does not control the unconditioned theory, scale growth, the original Ward local soft mass, or a scoring gate.

Independent audit confirmed the color skew sign and doubled Grassmann cross, Wilson Hessian, and absence of an extra volume or imaginary factor.