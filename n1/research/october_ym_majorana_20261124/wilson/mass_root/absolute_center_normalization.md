# Full probability-Haar normalization of the fixed-volume center response

OpenAI Codex, separate normalization calculation by the author of the [absolute response](absolute_center_response.md). In the real Pauli angle metric take $U=\exp(i t\cdot\sigma/2)$ at identity. The group is a round three-sphere of radius two, so its volume is $16\pi^2$ and its unit probability Haar has density $(16\pi^2)^{-1}$ relative to invariant Riemannian volume. The Wilson plaquette action is $4(1-\cos(|t|/2))=|t|^2/2+O(|t|^4)$. Use the full $4V$-link space with product probability Haar and the $V$-vertex gauge group with this same metric.

At a regular uniformly diagonal flat connection the stabilizer is common Cartan rotation. Its induced length in the product vertex group is $4\pi\sqrt V$. The Riemannian volume of the vertex group modulo stabilizer is therefore $(16\pi^2)^V/(4\pi\sqrt V)$. The four angle tangent vectors in the link metric have norms $2\sqrt V/N_\mu$ and are mutually orthogonal and normal to all gauge gradients. Their volume factor is $16V$. The map from the full angular torus and gauge orbit is generically two-to-one by the Weyl reflection. The local Hessian transverse to flat connections is the curl Gram with unit quadratic coefficient as above. Each of its $9V-3$ directions gives $\sqrt{2\pi}g$ times the inverse singular value. The nonzero neutral modes supply $\prod_{k\ne0}\lambda(k)^{-1}$ after including the orbit Jacobian. Both real charged sectors supply the full angular factor $w$ by the [real-site determinant review](regular_flat_response_review.md). Thus the coefficient multiplying $g^{9V-3}w(\theta)d^4\theta$ is exactly

$$
 C=(16\pi^2)^{-4V}\frac{(16\pi^2)^V}{4\pi\sqrt V}
       \frac{16V}{2}(2\pi)^{(9V-3)/2}
       \prod_{k\ne0\ {\rm periodic\ momenta}}\lambda(k)^{-1}.
$$

At each center the singular factor in $w$ is $(4\sum_\mu t_\mu^2/N_\mu^2)^{-2}$. The integral of its unit-sphere coefficient is $2\pi^2 V/16$. The sixteen centers, the middle-shell length $\log(1/g)/2$ and the other regular charged factors therefore give the independent absolute check

$$
 \lim_{g\downarrow0}\frac{Z_{\rm gauge}}{g^{9V-3}\log(1/g)}
 =
 2\pi V^{3/2}(16\pi^2)^{-3V}(2\pi)^{(9V-3)/2}
      \prod_{k\ne0\ {\rm periodic\ momenta}}\lambda(k)^{-3}.
$$

Dividing this quantity by $C$ recovers $\pi^2 V\prod_{k\ne0}\lambda(k)^{-2}$ in the original signed response. No change to its factor, theta domain or determinant power is required. As a direct normalization check on the local singular model, the one-site four-quaternion integral has no regular link displacements. The maximizing toron and three transverse planes supply $16\cdot4\cdot4\pi/(2\pi^2)^4$ after including all center signs. The two transverse Gaussian triples supply $\pi^3/(8^3|a|^4)$, and $\int_{[-1,1]^3}|a|^{-4}da'=\pi^2/4$ on $a_l=1$. The half logarithmic radial width then gives $1/(256\pi^2)$, agreeing with the formula specialized to an empty momentum product.
