# Coherent stopped-walk dressing removes the spanning-tree flat gradient cost

Fix a finite connected spatial graph, root \(a\), and real profile \(f\) with \(\sum f_x^2=1\) and \(f_a\ne0\). At site \(x\) average the adjoint parallel transport to \(a\) over simple random walk stopped at its first visit to \(a\). On the finite graph the stopping time is almost surely finite and has finite expectation; absolute values of all rotations are at most one. Set the root path to the identity. Use this averaged matrix times \(f_x\) as the \(x\) block of a three-row matrix \(W\) in the site/color space. It obeys gauge covariance: local site rotations act on the block columns and the root rotation on the three rows. Whiten by \(Q=(WW^T)^{-1/2}W\); since \(WW^T\succeq f_a^2 I\) from the immediate-stop block, this defines an orthonormal covariant frame for every gauge field. Its normalized odd Clifford blade is an exact gauge-invariant involution.

At flat links \(W_x=f_x I\). A link derivative is \(f_x J_c a_{\ell x}\) where \(a_{\ell x}\) is the signed expected net number of traversals of oriented edge \(\ell\) before hitting \(a\), and \(J_c\) is the antisymmetric color generator at the common frame. Whitening has zero first derivative there because the variation of each block is antisymmetric. The exterior blade removes the common mean infinitesimal rotation \(\bar a_\ell=\sum_x f_x^2a_{\ell x}\), so the gradient squared summed over link and color, measured in normalized fermion trace, is exactly
\[
 6\sum_x f_x^2\sum_\ell |a_{\ell x}-\bar a_\ell|^2 .
\]
Expected occupation counts before absorption divided by site degree obey the Dirichlet Green equation with source \(\delta_x\) and drain at \(a\). Thus the expected signed edge traversals are electrical unit currents \(\nabla\Delta^+(\delta_x-\delta_a)\) (the additive potential constant is irrelevant). After centering over \(x\) they are \(\nabla\Delta^+(\delta_x-\sum_y f_y^2\delta_y)\). Among all unit flows from site to root these centered currents minimize the quadratic: every other centered flow differs by a divergence-free flow orthogonal to gradients. For uniform \(f\) on the three-dimensional spatial torus the cost is
\[
 \frac{6}{N^3}\operatorname{Tr}\Delta^+
 =\frac{6}{N^3}\sum_{k\ne0}\frac1{4\sum_i\sin^2(\pi k_i/N)}
 =O(1).
\]
The last bound follows from the three-dimensional shell count and \(\sin(\pi k_i/N)\gtrsim |k_i|/N\) on symmetric momentum representatives. The [single-tree cost](ODD_TREE_DRESSER_EXACT_LINK_INFLUENCE.md) is instead \(\Omega(N)\) for the uniform packet.

This is an exact flat tangent result for a globally defined mark. It is *not* a weighted kinetic theorem: stopped paths can be long, path interference can make the whitened Gram approach its only uniform floor \(f_a^2\), and the interacting AP two-time norm still requires a coherent link comparison. It does suggest testing short killed-walk packets inside regular blocks as a possible way to control that conditioning.
