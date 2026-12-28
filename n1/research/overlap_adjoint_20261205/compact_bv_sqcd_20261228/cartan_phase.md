# A quantized phase on the Cartan branch

Take a compact connected semisimple $G$, one real adjoint matter module $W=\mathfrak g$, no superpotential and the normalized summed-column vertex of [Unit mass](unit_mass.md). Use the small common collar of [Wrapped collar](wrapped_collar.md). The soft limit $t\downarrow0$ is at fixed spacing, box and $g>0$. This note computes the surviving phase from the microscopic Pfaffian, proves **strict positivity** of the limiting gauge integral at every regular modulus and identifies its weak continuous-field limit. The positivity proof in section 3 works for **any torus stabilizer** in (3) of Unit mass. No analytic continuation of a determinant logarithm on a singular link is needed.

## 1. The root formula

Write $q=x+i y$ for the scaled root in the scalar field. D-flatness is $[x,y]=0$ by invariance of the real metric. The commuting elements can be put in a common Cartan $\mathfrak t$ with torus $T$. Regular pairs have $\alpha(q)\ne0$ for every root, meaning the complex-linear extension of the real root with infinitesimal eigenvalue $i\alpha(X)$. For such a pair a generic real linear combination has maximal torus centralizer, so the whole stabilizer is $T$. The complex normal is $\mathfrak t_{\mathbb C}$, and the quotient with its horizontal metric is the regular part of $\mathfrak t_{\mathbb C}/{\rm Weyl}$. In particular (3) of Unit mass uses the ordinary Euclidean volume modulo the finite Weyl action. There is no additional squared Vandermonde factor.

Let $n_{\mu\nu}\in\ker(\exp:\mathfrak t\to T)$ be the period of the torus plaquette logarithms through the oriented $\mu\nu$ plane. With orientation $1234$ put
$$
       n_{\alpha,\mu\nu}=\alpha(n_{\mu\nu})/(2\pi)\in\mathbb Z,\qquad
       P_\alpha=n_{\alpha,12}n_{\alpha,34}
              - n_{\alpha,13}n_{\alpha,24}
              + n_{\alpha,14}n_{\alpha,23}.
$$
Here the period lattice is that of the **actual** group. The phase in [Paired mass (5)](paired_mass.md) is exactly
$$
                  \boxed{\displaystyle
        \Phi_q(n)=\prod_{\alpha>0}
            \left(\frac{\alpha(q)}{\overline{\alpha(q)}}\right)^{P_\alpha}.}
                                                                    \tag{1}
$$

To see this, on the real root plane write $\operatorname{ad}X=\alpha(X)J_\alpha$ with $J_\alpha$ orthogonal and $J_\alpha^2=-1$. Then $L_qX=[X,q]$ acts on that plane by $-\alpha(q)J_\alpha$, so the real identification in Paired mass can use $-J_\alpha$. Its unitary $U_q$ on the plane is the scalar $e^{-i\arg\alpha(q)}$. On the complex root line the infinitesimal curvature is $i f_\alpha$ with periods $2\pi n_{\alpha,\mu\nu}$. The sign convention of [Common index (2)](common_index.md) gives line index
$$
                  -\frac1{8\pi^2}\int f_\alpha\wedge f_\alpha=-P_\alpha .
$$
The other line has the same index, so the real plane gives $-2P_\alpha$. In this application use the small collar for the torus with its faithful restriction and root lines. The same periods occur in the smooth extension by the abelian face identity in that theorem. Equivalently the two-form can be replaced by its constant harmonic representative in the integrated square. Substitution into (4) of Paired mass proves (1). Reversing a root, changing a lift of an argument or applying a simultaneous Weyl transformation leaves it unchanged.

This calculation applies also to the nonzero masses of the original constant-background determinant (6) of Paired mass. The normalized vertex keeps the phase in the actual unpinned limit on all flux sheets. In the original infinitely heavy limit the modulus can instead vanish on exactly the sheets on which the phase matters.

## 2. Angular selection and a holomorphic function

Under the common rotation $q\mapsto e^{i\vartheta}q$ the multiplier is $e^{2i\vartheta\sum_{\alpha>0}P_\alpha}$. Integrating a rotation-invariant modulus test therefore annihilates every flux with $\sum P_\alpha\ne0$. With an angular Fourier component of charge $j$ the condition is $j+2\sum P_\alpha=0$. For rank one and no modulus insertion this leaves precisely $P_\alpha=0$, with unit factor on each surviving sheet. For higher rank the separate arguments of all roots are generally correlated. A vanishing sum does not entitle one to discard their phase factors one by one. For $SU(2)$ take the coroot period $2\pi i\,{\rm diag}(1,-1)$. Each $n_\alpha$ is then twice the corresponding integer flux. For $SO(3)$ the generator of periods is half as large. Thus on the plane-flux pair of integers $n_{12}^{\rm int}=n_{34}^{\rm int}=1$ the two powers in (1) are $4$ and $1$ respectively.

There is a local holomorphic representation of the coefficient of $f\wedge f$. With a positive real scale $\Lambda$, choose logarithm branches on a simply connected regular patch and set
$$
 \mathcal F_{\log}(q)=
      \frac12\sum_{\alpha>0}\alpha(q)^2
                 \left(\log\frac{\alpha(q)}{\Lambda}-\frac32\right).
$$
Then
$$
 \begin{split}
 \nabla^2\mathcal F_{\log}
          &=\sum_{\alpha>0}\alpha\otimes\alpha\log(\alpha(q)/\Lambda),\\
 \Phi_q(n)&=\exp\left[\frac{i}{4\pi^2}
       \int (\operatorname{Im}\nabla^2\mathcal F_{\log})(F_T\wedge F_T)\right].
 \end{split}                                                       \tag{2}
$$
Here $F_T$ is the real torus curvature in Lie algebra coordinates. Indeed the integral of the square of each $\alpha(F_T)$ is $8\pi^2 P_\alpha$. A circuit of one simple root hyperplane changes the Hessian by $2\pi i\,\alpha\otimes\alpha$ but leaves (1) unchanged. Differentiation gives the simple-pole tensor $\sum\alpha^{\otimes3}/\alpha(q)$. The coefficient of a common logarithmic dilation uses $\sum_{\alpha>0}\alpha\otimes\alpha=-\tfrac12{\rm tr}_{\rm ad}(\operatorname{ad}(\cdot)\operatorname{ad}(\cdot))$ on the Cartan. This derives the **imaginary topological coefficient** from the lattice. The formula does not determine the physical real kinetic coefficient, a nonperturbative prepotential, or a metric of an interacting Coulomb branch.

## 3. Positivity without a small-coupling limit

Fix a regular $q$ and a finite even torus. The gluino of $T$ is free, its Pfaffian a positive constant. The scalar normal directions are also free. Write $\mathcal W$ for the product of the restricted real positive plaquette weights. We claim that
$$
                   \int_{T^{4V}}\mathcal W(h)\Phi_q(n(h))\,dh>0     \tag{3}
$$
at every fixed $g>0$. It suffices that the weights be real, even, nonnegative, positive near the identity and supported in the stated small chart. The measure with this phase also satisfies site reflection positivity on gauge tests in a time half.

We first give a local representative of $P_\alpha$. Use lattice units and let $c_{\mu\nu}$ be the closed real two-cochain $\alpha(\log h_{\mu\nu})/(2\pi)$. Define its cell-centered values by averaging the four parallel oriented faces of each four-cell:
$$
      \overline c_{\mu\nu}(x)=\tfrac14(1+S_\rho)(1+S_\sigma)c_{\mu\nu}(x),
          \qquad \{\rho,\sigma\}=\{1,2,3,4\}\setminus\{\mu,\nu\},
$$
where $S$ is the positive shift. Then
$$
            \sum_{\text{cells }x}
           \big(\overline c_{12}\overline c_{34}
              -\overline c_{13}\overline c_{24}
              +\overline c_{14}\overline c_{23}\big)(x)=P_\alpha .  \tag{4}
$$
Here is a direct proof. In a Fourier mode $p$ remove $e^{i(p_\mu+p_\nu)/2}$ from the two-cochain coefficient, so its argument is centered on its face. Closedness becomes exterior multiplication by $\sin(p/2)$ equal to zero. At nonzero momentum the adjusted coefficient is therefore $\sin(p/2)\wedge u$ for some vector $u$ by elementary exterior algebra. The cell average supplies the common center phase $e^{i\sum p_i/2}$ times the cosines of the two complementary half angles. In the product with momentum $-p$ this yields the same product of four cosines for each complementary pair of faces. The symmetrized Pfaffian pairing is zero because both two-forms have the common sine factor. If a component equals $\pi$, at least one cosine vanishes directly. At zero momentum use the face means $n_{\alpha,\mu\nu}/(N_\mu N_\nu)$ and the cell count $\prod N_\mu$, which gives (4).

Reflect in the two site planes $x_4=0,N_4/2$. Every four-cell is entirely on one side including its boundary, and the density in (4) changes sign under this reflection by orientation. For the two half lattices take all plaquettes in the respective interiors and the time plaquettes incident on the bounding planes. Leave the purely spatial plane plaquettes in a separate nonnegative weight. Thus, conditional on the two sets of spatial plane links, the phase splits into the product of the positive-half phase and the reflected complex conjugate. Products of local phase factors may be extended arbitrarily off their logarithm charts on weight-zero configurations. At fixed plane links with positive boundary weight every combination of supported half configurations glues, with closed logarithms and (4). Consequently for a test $A$ in the positive half the integral of $(\Theta A)A$ equals
$$
            \int dB\,\mathcal W_{\rm plane}(B)
              \left|\int dh_+\,\mathcal W_+(h_+,B)\,
                             e^{i\theta_+(h_+,B)} A(h_+,B)\right|^2 ,
                                                                    \tag{5}
$$
where $\theta_+$ uses the sum of $2\arg\alpha(q)$ times (4) over just that half. This is site reflection, including plane variables, with complex conjugation. It does not assert one-step link reflection for the angle term.

For strict positivity choose identity plane links and $A=1$. Glue any supported positive half to a trivial negative half. The spatial periods then vanish on the boundary slice and hence everywhere. All $P_\alpha$ vanish. The trivial half contributes zero to (4), so the supported positive half has phase one. Its integral is strictly positive by a neighborhood of the identity. The inner integral in (5) is continuous near the identity boundaries by the compact integrals and the vanishing plaquette weights at the edges of the logarithm charts. Thus (5) is strictly positive. This proof also establishes (3) for a general torus stabilizer in [Unit mass (3)](unit_mass.md). Indeed decompose $W_{\mathbb C}$ into torus weights. A commuting $U_q$ acts on the multiplicity space of each weight. In (4) of Paired mass it gives $\det(U_{q,\alpha})^{-P_\alpha}$ since the signed zero dimensions differ by $-P_\alpha$ on one line. This is again a fixed real coefficient times the local quadratic form in the phase exponent, for each weight, with zero contribution on the trivial weight. For this generalization choose the simultaneous collar for all the weights. Integrating over $q$ with its positive cone weight preserves positivity and the strict vacuum lower bound at the given box.

## 4. Physical weak sequence and the flux diagnostic

At small $g$ use [Wrapped collar section 4](wrapped_collar.md#4-any-inherited-torus) in the actual torus restriction. The phase is one on the zero sheet. For each fixed set of normalized curvature probes the difference from zero flux is $O(e^{-c/g^2})$ uniformly in the even box and in $q$, including normalization. The unbroken gluino has no holonomy dependence. Here the normal is the complexification of a real Cartan and may use a real orthonormal frame, so $B=I,J_N=0$ in [the split spin formula](unit_spinors.md). In particular both normal fermion coordinates have the ordinary separate free law. The modulus can again be retained by $\sqrt V q$ with a frame choice modulo the Weyl group.

Take $a\to0$, $Na\to\infty$, $g\to0$ and then choose $t$ at each fixed step by [the principal diagonal](principal_continuum.md#3-a-diagonal-on-the-original-integration-spaces). The conclusion for smooth separated linear fields is a free Cartan vector and a free Cartan chiral multiplet per rank, with the topological phase already controlled before the continuum limit. The torus curvature multiplier and estimates are [Torus (1)–(2)](torus.md). For gauge and scalar normal spinors use the AP scaling (1) of Principal continuum. Applying the free eight-charge representation of [Extended abelian charges](extended_abelian.md) to this product gives the extra transformations of the limiting field algebra, with the diagonal Weyl-invariant sector if only such tests are used. This last algebra statement concerns the limit. It does not assert that the nonlinear finite vertex preserves an eight-charge action. The unpinned four-ghost weighted comparison is the one proved in [Unit spinors section 3](unit_spinors.md#3-exact-source-transfer-and-its-limitation).

One can still detect (1) **before** discarding flux sheets by fixing the sheet and testing the angular dependence, or by an angular source balancing the integer in section 2. Measuring only unconditioned smooth linear fields at weak coupling loses that information. See [the numerical and exact checks](check_cartan_phase.py) for nonconstant closed cochains, reflected halves, root signs, angular selection and the holomorphic Hessian.
