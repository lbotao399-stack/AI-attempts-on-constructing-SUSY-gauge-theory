# A polynomial auxiliary source for all sixteen components

The [nine-dimensional bound](extended_planes.md) concerns independent ordinary Gaussian fields with fixed covariance and spin increments linear in the ghost. There is a different construction for **the whole ghost space**. Use an even auxiliary spinor of ghost number one, a linear constraint and a Wick functional with polynomial covariance. The square then closes off shell in the constrained classical algebra. The associated weighted BV equation is defined on an **ambient** space, even on the pure cone and the zero ghost. On the compact lattice its pushforward is the original master **defect**. There is no gauge fixing, ghost integration or division by a chiral determinant.

The seven-dimensional auxiliary bundle off the pure cone is the one of [Alexandrov, Krotov, Losev and Lysov, arXiv:0707.1906, (7)–(14)](https://arxiv.org/pdf/0707.1906). Our aim is to do source operations through the change of rank. We use the spinor normalization and the polynomial matrix $M=zz^T-\widetilde\sigma(V)/2$ of [Clifford (2)–(5)](extended_clifford.md). The distinction between the algebraic constraint and the support of a particular Wick functional matters at that change.

## 1. Algebra over the commuting spinors

For each adjoint color add $a\in S=\mathbb C^{16}$ of even parity and ghost number one. Its ambient antifield $a^*$ is odd with ghost number $-2$. Keep $z$ even of ghost number one, and impose on field expressions
$$
                T_A(z)a=z^T\sigma_A a=0\qquad(1\le A\le10).         \tag{1}
$$
On a continuum jet space take the differential ideal including all derivatives of (1) for **constant** $z$. On it one has
$$
         M \sigma^A a=-V^A a,\qquad
         T_A M=0,\qquad \sigma(V)a=0 .                             \tag{2}
$$
The first identity is [Clifford (4)](extended_clifford.md) multiplied by $a$. The third follows by contracting the symmetric Fierz identity with $z,z,a$. No choice of frame is made.

Use the classical action and the ordinary representative of [Classical (1)–(8)](extended_classical.md). Keep its $z,\tau,c_0,B$ rows. Write $s^a$ for the following replacement of the spin row and its companion:
$$
        s^a\Psi=s\Psi+a,\qquad
        s^a a=[c_0,a]+\tau^\mu\partial_\mu a+M E,\qquad
        E=\sigma^A D_A\Psi .                                       \tag{3}
$$
The auxiliary law preserves (1) by (2), and the table is homogeneous of ghost number one. One may equally use the covariant gauge ghost of Classical (9), with $[c,a]+\tau^\mu D_\mu a$ in (3).

**Strict square in the constrained algebra.** Write $Q^a$ for just the spin part. On $B_A$ the extra term in $(Q^a)^2$ is $T_A a=0$. On $\Psi$ it is $M E$, giving $-V^A D_A\Psi$ after cancellation of Classical (5). On $a$,
$$
             (Q^a)^2 a=M Q E+M\sigma^A D_A a
                            =-V^A D_A a.                           \tag{4}
$$
Indeed $Q E$ is in the image of $T^T$ by the variation of the invariant classical action in [Auxiliary action section 2](extended_auxiliary.md#2-classical-action-and-square). In the second term apply (2) to the covariant derivative, valid in the differential ideal. The gauge and translation cancellations of Classical now give $(s^a)^2=0$ on all fields and ghosts modulo that ideal. The covariant ghost change uses $T_\mu a=0$. This proves closure even before specializing the value of $V$ or setting a field equation to zero. No nilpotence on arbitrary unconstrained $a$ is implied.

## 2. The actual source functional

At any finite list of spacetime and color indices, tensor the following functional using the same ghost where appropriate. At one index put
$$
 \begin{split}
   \mathcal W_M[p]&=
      \left.\exp\!\left(\tfrac12 M_{ij}\partial_{a_i}\partial_{a_j}\right)
                               p(a)\right|_{a=0},\\
   \mathcal W_M[e^{b^T a}]&=e^{b^T M b/2},\\
   \mathcal W_M[a_i p]&=M_{ij}\mathcal W_M[\partial_{a_j}p].
 \end{split}                                                       \tag{5}
$$
The exponent terminates on each polynomial and the second line is a formal source identity. These equations define a normalized **linear functional**, with bilinear and in general complex covariance. No positive measure on the complex spinors is needed. As a formal density in ambient coordinates write
$$
        W_M=\exp\!\left(\tfrac12 M_{ij}\partial_{a_i}\partial_{a_j}\right)
                                                    \delta_0(a).
$$
This is a finite sum of delta derivatives at every order in $z$, using flat real coordinate derivatives and complex coefficients. Take the dual pairing with tests over the real coordinates, or equivalently use (5) on complex polynomials. Multiplication by polynomials and differentiation of this density are defined. A product of two such densities **on the same auxiliary variable** is never required.

There are four useful identities for handling arbitrary mark and ghost derivatives:
$$
 \begin{aligned}
       (a_i+M_{ij}\partial_{a_j})W_M&=0,&
       (T_A a)W_M&=0,\\
       \partial_{z^\alpha}W_M
          &=\tfrac12(\partial_{z^\alpha}M_{ij})
                              \partial_{a_i}\partial_{a_j}W_M,&
       \mathcal W_M[p(a)e^{b^T a}]
          &= e^{b^T M b/2}\,\mathcal W_M[p(a+M b)] .
 \end{aligned}                                                     \tag{6}
$$
All follow from (5) by testing on an exponential, or directly from the differential expression. The third is required for global-ghost antifield insertions. For example, differentiating the zero identity on $T_A a$ also produces $(\partial_z T_A)a$. Holding the auxiliary support fixed would give an incorrect mixed contact.

On a space with a frame $N$ of [Auxiliary action (1)](extended_auxiliary.md), (5) agrees with integrating $a=NH$ over its real unit Gaussian $H$. The law of the image of (3) for constant $z$ is exactly the pushforward of (3) there since $NN^T=M$. This statement concerns polynomial moments and the field law. At a complex pure ghost the rank of $N$ can exceed the rank of $NN^T$. The resulting cancellations on polynomial tests are part of (5).

## 3. A weighted master equation and its compact counterpart

Use first the finite-mode free system of [Abelian (6)](extended_abelian.md) including its common nonzero modes, periodic spin structure for that calculation, abelian gauge ghost and finite global ghosts. Include $a$ on the same modes. Take an orthonormal real Fourier basis with the common mode pairing, using (5) on each basis vector with the same $z$. Let $H^a=\sum_i(-1)^{p_i}q_i^*s^a q^i$ in ambient variables, **linear** in all the antifields. Use $\rho=e^{S_0}$ there and product $W$ of the $W_M$. With the flat auxiliary reference extend the divergence of [BV (1)](bv.md) by $\Delta_a=\sum_i\partial_{a_i}\partial_{a_i^*}$. Then
$$
                        (\Delta+\Delta_a)(\rho W e^{H^a})=0 .       \tag{7}
$$
Indeed the divergence of the table is zero by the original calculation and the zero trace of the added translation. The original action variation was zero, and its new term $a^T E\,\rho W$ cancels $\rho(M E)^T\partial_a W$ by (6). The action of the translations on $W$ vanishes since these rotations in mode space preserve its covariance and constant term. The term in the divergence linear in antifields after removing $e^{H^a}$ is
$-\rho W\sum_i q_i^*(s^a)^2 q^i$.
It vanishes by (1), (4) and (6), including on all retained derivatives by linearity. There is no differentiation of $W$ against a $z^*$ term in the unmarked lift, since $s^a z=0$. This proves (7) as a weighted distributional identity, with no logarithm. It does not define a BV Laplacian on the singular quotient by (1). For interacting classical fields (4) still holds, without assuming a continuum trace.

For the actual compact integral take all the hypotheses of [Extended lattice sections 1–3](extended_lattice.md). Keep every original microscopic field and the original positive-exponent weight $\rho$. Use one ambient $a$ per site and color, with the AP spin lift. Use the second row of (3) in the form
$$
               s^a a=R a+M E,\quad
               R a=[c,a]+\tau^\mu\nabla_\mu^c a,\qquad
               E=\partial_\Psi^L S_{\rm spin}.                     \tag{8}
$$
Here $\partial_\Psi^L\rho=E\rho$ includes the independent algebraic spinors and the actual lattice kinetic and vertex terms. All operations may use the smooth supported continuation of [Centered BV section 6](centered_bv.md). Use site $M_x=M(z_x)$ in (5) and keep both arbitrary spin profiles and the global choice. Product color pairings are invariant under the adjoint, including disconnected group elements. The shift $a$ in $s^a\Psi$ has precisely the principal spinor transition.

**Exact defect and pushforward.** In the ambient weighted calculus,
$$
 \begin{aligned}
 \Omega^a&=\rho W e^{H^a},\\
 (\Delta+\Delta_a)\Omega^a
    &=e^{H^a}\left[(s^a+\operatorname{div}s^a)(\rho W)
                      -\rho W\sum_i q_i^*(s^a)^2 q^i\right],\\
 \pi_*\Omega^a &=\rho e^{H_1+\theta^T M\theta/2},\\
 \pi_* (\Delta+\Delta_a)\Omega^a
    &=\Delta\big(\rho e^{H_1+\theta^T M\theta/2}\big).
 \end{aligned}                                                     \tag{9}
$$
Here $\theta=\Psi^*$, $H_1$ is the original linear lift and $\pi_*$ pairs the auxiliary variables against the constant function one at $a^*=0$. The second line is the linear-lift identity with the usual smooth product rule against a distribution. Its scalar spin variation again cancels the added $a^T E$ by (6), leaving the actual original breaking. The new gauge part of $R$ preserves $W$. For general profiles keep the other part acting on the density. Neither imposing (1) on arbitrary lattice transports nor commuting a local $M$ through a difference would be valid.

For the third line the only extra exponential on that slice is $e^{-\theta^T a}$. Use (5) with $b=-\theta$. For the fourth integrate the added total derivatives by parts. At every coefficient any remaining derivative passes through the pairing including the derivative of $M$ in (6). The same proof gives $\pi_* (\Delta+\Delta_a)(P\Omega^a)=\Delta\pi_*(P\Omega^a)$ with arbitrary polynomial insertions, interpreted in the prescribed order. In particular marks in $a$ have mean $-M\theta$ and covariance $M$ on this slice. Before setting $a^*=0$, the full integral over $a$ is
$$
        \rho\exp\!\left(H_1+a^{*T}M E+
                     \tfrac12 b^T M b\right),\qquad
        b_i=-\theta_i+\sum_j a_j^* R_{ji}.                          \tag{10}
$$
Keep this order of the odd factors. One can attach any number of ordinary sources before differentiating (10). In (9) the original right side is exactly [Extended lattice (4)](extended_lattice.md), including the term quadratic in $\theta$ for local profiles. This is an all-rank statement about the compact law, with no claim that its broken charge is an exact symmetry.

## 4. The constraint and the radical of measurements

At one auxiliary index fix a complex ghost $z$. The radical of the pairing $(p,q)\mapsto\mathcal W_M[p q]$ is precisely the ideal of functions vanishing on $\operatorname{im}M(z)$. In fact the last identity of (6) tests the heat polynomial $e^{M\partial^2/2}p$ on that image. Both the heat transformation and its inverse preserve the ideal of the image since every differentiation in a diagonal factorization of the symmetric matrix is tangential to the image. Thus vanishing for all polynomial spectators is equivalent to the claimed restriction. This also proves the assertion over polynomial $z$ by testing at every complex value. In particular one can compute the latter radical as the kernel of substitution $a\mapsto M(z)u$ with independent indeterminates $u$.

At a non-pure ghost this image is all of $\ker T$ by Clifford (5). At a nonzero pure ghost the respective dimensions are one and eleven. At the zero ghost they are zero and sixteen. Over variable $z$ the reduced algebraic closure of the non-pure image family nevertheless has the entire constraint (1) as its point set. We give the one-index argument. If $a$ is non-pure, keep it fixed and vary $z$ in $\ker T(a)$. This space contains a non-pure vector. Indeed in the frame of [Ghost planes (4)](extended_planes.md) for $V(a)$, $a$ is a non-null vector of the first half and its perpendicular in that half contains unit vectors. Thus every such $z$ can be approximated in the constraint by non-pure $z$.

Conversely for fixed nonzero pure $z$ choose a nonzero vector $v$ annihilating $z$ by Clifford (5). It is null. In the frame for $v$, $z$ is in the first half and its perpendicular there contains a unit vector $a$. This gives a non-pure $a$ in $\ker T(z)$. At $z=0$ the assertion is immediate. In each of these linear fibers the non-pure $a$ are therefore dense. The two approximations prove the closure claim. The non-pure incidence is a rank-seven vector bundle over the open set $V\ne0$ in $\mathbb C^{16}$, so its closure is irreducible of dimension 23. By the complex Nullstellensatz the one-index polynomial radical is the radical of the ten displayed equations. This does not require those equations to cut out a reduced scheme. For many indices sharing the same $z$ the substitution test still applies to the joint matrix. The one-index density argument does not give independent choices of the perturbing ghost for each color.

For the shared-ghost case [Joint incidences (1)–(3)](extended_incidence.md) gives the extra rank conditions, a simultaneous perturbation and a smooth resolution.

Consequently one must specify the order of specialization. On a pure fiber even the polynomial $a_i$ paired against arbitrary spectators uses only the line of $z$ in (5). Restricting the variable-ghost incidence to the same point allows many more auxiliary directions. The weighted formula safely differentiates first. Equations (5)–(10) keep all the ghost components without a single set of sixteen ordinary linear supersymmetries on independent fields. See [finite tests](check_extended_wick.py).
