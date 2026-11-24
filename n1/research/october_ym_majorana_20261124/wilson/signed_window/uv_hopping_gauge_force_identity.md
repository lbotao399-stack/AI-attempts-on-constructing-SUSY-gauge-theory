# Equality of the rooted hopping and Wilson plaquette susceptibilities

Take the finite signed thermal Wilson regulator with its original oriented Pfaffian $P_m$ and Wilson energy $S_g$ including the coupling. Let a fixed rooted spanning tree transport $t=-i\sigma_3/2$ from the root to $x$ as $t_x(U)$. For one real parameter $b_e$ per positively oriented edge $e=(x,y)$ use the transformation
$$
                  (\Phi_b U)_e=e^{b_e t_x(U)} U_e
$$
and the inverse of this link for the negative orientation. All links used by the tree can carry sources. The same observables on a fixed patch are obtained by extending its rooted tree to a spanning tree of the torus.

First, $t_x(\Phi_bU)=t_x(U)$ at every vertex. Transport this identity outward from the root: on a positive tree edge $e$ used from $x$ to $y$, the defining transport is $t_y=U_e^{-1}t_x U_e$. The new left exponential commutes with $t_x$, so the formula gives the same $t_y$. Traversing the edge in reverse instead uses $t_x=U_e t_y U_e^{-1}$, and the new link can also be written $U_e e^{b_e t_y}$. The same induction applies. Thus $\Phi_b\Phi_c=\Phi_{b+c}$. It also preserves product Haar measure exactly. Order tree edges from root outward: a positive edge directed away from the root is a left translation with an ancestor-determined generator, and an inward edge is the right translation by the ancestor-determined generator in the preceding display. With the tree fixed each off-tree edge changes by an ordinary left translation. Successive Haar invariance proves the claim, including periodic seams.

Allow distinct real arrays $b,c$ for the gauge and gluino couplings, with their source derivatives applied holding the tree rule fixed. The change of variables $U'=\Phi_b U$ gives
$$
 Z(b,c)=\int e^{-S_g(\Phi_b U)}P_m(\Phi_c U)\,dH(U)
       =\int e^{-S_g(U')}P_m(\Phi_{c-b} U')\,dH(U')
       = Z(0,c-b).                                                  \tag{1}
$$
The original spin seam is fixed. The fundamental Haar change leaves the adjoint transported hopping and its reverse exactly as in the [complete source Hessian](uv_hopping_full_susceptibility.md). A global rotation reversing $t$ gives $Z(0,c)=Z(0,-c)$, hence the one-derivative mean vanishes. The two diagonal Hessian blocks of $-\log Z$ at the origin are identical, and each off-diagonal block is their negative. These identities apply to every extent, coupling and mass with $Z(0,0)>0$, retaining every compact configuration.

In particular write $S'_g(b)=\partial_s S_g(\Phi_{sb}U)|_0$ and $S''_g(b)=\partial_s^2 S_g(\Phi_{sb}U)|_0$. The original physical signed gauge expectation, denoted by angled brackets, satisfies
$$
 \left\langle S''_g(b)\right\rangle-
       \left\langle S'_g(b)^2\right\rangle+
       \left\langle S'_g(b)\right\rangle^2
      =-\left.\partial_s^2\log Z(0,sb)\right|_0.                   \tag{2}
$$
On the left each derivative is the ordinary derivative of the original plaquette action, including repeated-link and cross-edge terms when a plaquette contains multiple marked edges. One can evaluate these insertions from link data alone. On the signed logarithmic trajectories and common shrinking window of the hopping theorem, take its smooth midpoint row $b_R$ and then $b_{\rho R}$ for fixed positive $\rho$. Subtracting (2) at the two scales gives the actual gauge response
$$
 \frac{\log\rho}{6\pi^2}
 \int_{\mathbb R^4}\sum_{\substack{\mu<\nu\\{\rm coordinate\ planes}}}
                (\partial_\mu A_\nu-\partial_\nu A_\mu)^2\,d^4x
$$
in the limit. This response measures the matter-induced gauge-force subtraction. In the pure Haar–Wilson measure with constant Pfaffian its left side vanishes identically by (1).
