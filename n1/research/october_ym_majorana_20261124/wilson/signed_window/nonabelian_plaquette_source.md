# Non-Abelian background response using Wilson plaquettes alone

Use the original finite thermal Wilson integral and the rooted tree of the [hopping source](uv_hopping_nonabelian_source.md). For each positive edge $e=(x,y)$ let $B_e$ be a prescribed fundamental $SU(2)$ matrix in the root frame. Let $h_x(U)$ be the ordered product of the original links along the tree path from the root to $x$, using the inverse on a reversed traversal. In particular the root has $h=I$. The source acts by
$$
 (\Phi_B U)_e=h_x(U)^{-1}B_e h_x(U) U_e .
$$
The negatively oriented link is the inverse of this complete product. The same definition applies when a source acts on a tree edge. Write $b_x$ for the tree product along that path formed from the external $B$ alone. Then
$$
 h_x(\Phi_B U)=b_x h_x(U).
 \tag{1}
$$
Indeed, for a positively traversed tree edge $h_y=h_x U_e$, which gives the induction step. For a reversed traversal use $h_y U_e^{-1}=h_x$ and $(\Phi_B U)_e^{-1}=U_e^{-1}h_x^{-1}B_e^{-1}h_x$. In both cases the new path appends the appropriately oriented matrix in its prescribed order.

Product Haar measure is preserved. Its independent coordinates are $h_x$ at all nonroot sites and $u_e=h_x U_e h_y^{-1}$ on the edges outside the tree. Integrating from the root outwards, each replacement of a tree link by its endpoint frame is a Haar translation or inversion at fixed ancestor frames. At fixed tree, each remaining change is a left and a right translation. Under $\Phi_B$ these coordinates become
$$
 h'_x=b_x h_x,\qquad u'_e=b_x B_e u_e b_y^{-1}.
$$
These are fixed translations in each separate coordinate. In particular $\Phi_B$ is a bijection. Given a second source $C$ in the same original frame, substitution of (1) on the positive edge gives
$$
 \Phi_C U=\Phi_{D}(\Phi_B U),\qquad
        D_e=b_x C_e B_e^{-1} b_x^{-1}.
 \tag{2}
$$
This formula keeps the external matrices in order on links with arbitrary overlaps. With $C_e=I$ it gives the inverse source $D_e=b_x B_e^{-1}b_x^{-1}$. Its support is exactly the support of $B$. A common rotation of the root conjugates every prescribed matrix. Averaging that rotation by probability Haar gives the same identities for gauge-invariant readouts.

Let $Z(B,C)$ be the integral with Wilson action $S_g(\Phi_B U)$ and oriented gluino Pfaffian $P_m(\Phi_C U)$, including the original spin seam. Applying (2) and product Haar invariance gives $Z(B,C)=Z(I,D)$ for every coupling and bare mass. In particular, for the inverse source $D$ just obtained,
$$
 \frac{Z(I,B)}{Z(I,I)}
 =\frac{Z(D,I)}{Z(I,I)}
 =\left\langle
       \exp\{S_g(U)-S_g(\Phi_D U)\}
   \right\rangle_m .
 \tag{3}
$$
For the first equality one can directly substitute $U'=\Phi_B U$ on the left. The brackets use the original signed vacuum. The observable involves only products of fundamental plaquette links and the specified tree transports. At a plaquette with multiple sourced edges its action contains all the products of those changes. Formula (3) holds throughout the compact domain, including zero Pfaffians. In the pure Wilson probability law the expectation on the right equals one identically, by the same substitution.

Take $B_e$ to be the ordered link of $sA$ from $x/R$ to $y/R$ as in the [finite-amplitude theorem](uv_hopping_finite_amplitude.md). Here $A$ is a smooth compactly supported connection and $s$ a fixed real amplitude. Let $k$ count the complex square-integrable zero modes of its massless adjoint Dirac operator on $\mathbb R^4$. The [Wilson lifting calculation](uv_hopping_zero_mode_lift.md) includes every such mode. Write $D(R)$ for the inverse source in (3). At $g_N^2=K/\log N$ in that theorem's signed mass interval, let $R\to\infty$ and $\rho R\le L_N$ with $R\le L_N$ and fixed $\rho>0$. Both expectations below are eventually positive. In the four orthonormal coordinate directions $\mu,\nu$ write $F_{\mu\nu}(sA)$ for the curvature of the original connection. Then
$$
 \log\frac{\left\langle e^{S_g(U)-S_g(\Phi_{D(R)}U)}\right\rangle_m}
                {\left\langle e^{S_g(U)-S_g(\Phi_{D(\rho R)}U)}\right\rangle_m}
 \longrightarrow
 \frac{k}{2}\log\rho+\frac{\log\rho}{12\pi^2}
 \int_{\mathbb R^4}
    \sum_{\substack{1\le\mu<\nu\le4\\\mathrm{coordinate\ planes}}}
        -2\operatorname{tr}_{\mathbf 2}\!\left(F_{\mu\nu}(sA)^2\right)d^4x .
 \tag{4}
$$
The integral uses the source metric on color, and the sum counts each coordinate plane once. Identity (3) transfers the measured hopping result verbatim. Its Taylor-coefficient version through arbitrary fixed degree follows from the [coefficient theorem](uv_hopping_nonabelian_source.md), including at zero source without any restriction on the profile. Here the support has physical diameter of order $R/N$ at fixed physical torus size.

There is also an absolute logarithmic asymptotic on this window. Use the full coefficient of $\log\rho$ in (4), including $k/2$. In the free infinite Wilson lattice the finite-amplitude proof yields the scale step $\Gamma(2R)-\Gamma(R)$ tending to this coefficient times $\log 2$ for real $R\to\infty$. For $R=2^j t$, $1\le t<2$, sum the $j$ consecutive increments. Given any tolerance, all increments with large lower radius obey it uniformly in $t$, by the definition of the real-variable limit. The finitely many other increments and the initial value are bounded uniformly on compact radius intervals by continuity and positivity of the finite supported free Pfaffian. Division by $\log R$ and then sending the tolerance to zero gives
$$
 \lim_{N\to\infty}
 \frac{-\log\left\langle e^{S_g(U)-S_g(\Phi_{D(R)}U)}\right\rangle_m}
      {\log R}
 =
 \frac k2+\frac1{12\pi^2}
 \int_{\mathbb R^4}
    \sum_{\substack{1\le\mu<\nu\le4\\\mathrm{coordinate\ planes}}}
          -2\operatorname{tr}_{\mathbf 2}\!\left(F_{\mu\nu}(sA)^2\right)d^4x .
 \tag{5}
$$
Indeed the finite-polynomial comparison in that proof gives an additive $o(1)$ error in the full logarithm for each $R\to\infty$ in its window. For nonzero curvature the plaquette expectation in (3) therefore tends to zero, while the corresponding pure expectation is exactly one at every cutoff. The exponential test changes with the cutoff and need not be uniformly bounded. For $|m_N|\le C g_N^2$ inside the signed interval the [trace-norm estimate](hopping_trace_ideal_improvement.md) proves (4) and (5) for every $R=o(g_N^{-1/4})$, including all $k$.
