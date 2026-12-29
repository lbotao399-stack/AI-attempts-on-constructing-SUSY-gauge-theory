# Unpinned reduction at fixed coupling

In [the original theory](principal_orbits.md#3-the-scalar-and-gauge-laws) the scalar quotient is independent of the limiting gauge orbit, but the broken fermions leave $\widetilde p_{\mathfrak m}^2$ on the unbroken gauge group. Here is an alternative onsite vertex giving **exactly the pure unbroken gauge law** with the original light summed-spinor propagator. It works for complex D-flat principal points, including cases where their complex tangent spaces have no real coordinate basis. No large vacuum, residual group, orbit chart or residual link field enters the definition of the action.

The modification concerns only the independent algebraic spinor in the Yukawa interaction. It changes the microscopic action. We do not use a quantum equivalence of this vertex to the unmodified one. In particular its SUSY and chiral variations must differentiate the modification.

## 1. A local matrix for any compact group

For a real orthogonal $G$-module $A$, take finitely many homogeneous real polynomial covariants
$$
                P_j:W\oplus W\longrightarrow A
$$
of degrees $d_j$ (including degree zero if needed), whose values at $x=(\operatorname{Re}\phi,\operatorname{Im}\phi)$ span $A^{G_\phi}$ at **every** $x$. Such a finite list always exists. Indeed for $a\in A^{G_\phi}$ the continuous equivariant function $gx\mapsto ga$ on the compact orbit can be uniformly approximated by real polynomials in ambient coordinates by Stone–Weierstrass. Average each approximation over $G$, with the inverse action on the output, to get polynomial covariants. Evaluation of all such polynomials is a vector subspace of the finite-dimensional $A$, hence closed. This gives the assertion with all homogeneous components allowed. The module they generate **over the entire ambient real polynomial ring** is a submodule of a finite free module over a Noetherian ring. A finite subset of the original homogeneous list therefore suffices to generate it. This step concerns only value spans. It needs no finite degree guess or smooth selection of a stabilizer.

Write $r=\sqrt{1+\|\phi\|^2}$ and let $f$ be the smooth scalar cutoff of [Reduction (3)](higgs_reduction.md), one up to 1 and zero above 2. Put
$$
 \begin{split}
   D_A(x)&=\sum_j r^{-2d_j}P_j(x)P_j(x)^T,\\
   B_A(x)&= I-\left(1-f(\|\phi\|^2/b^2)\right) f(rD_A(x)),
                              \qquad b\ge1.                         \tag{1}
 \end{split}
$$
This real symmetric positive contraction is smooth and covariant. The finite spectral calculus is smooth also at crossings by a Fourier integral of a smooth compact extension of $f$. Differentiation gives polynomial bounds at each fixed order, uniformly for $b\ge1$. In both chiralities set
$$
               L_\lambda=\lambda+B_{\mathfrak g}\chi_\lambda,
                    \qquad L_\psi=\psi+B_W\chi_\psi                 \tag{2}
$$
**only in the Yukawa term** of [Regulator (7)–(8)](regulator.md). Here $\mathfrak g$ carries the adjoint action. The kinetic and independent algebraic terms are unchanged. For a fixed definition one may use $b=1$. Alternatively as $s=t^{-1/2}\to\infty$ one can take $b=b_s$ with $1\le b_s=o(s)$ and $b_s\to\infty$. The vertex, including all its field derivatives, then agrees with the original one on each fixed bounded set eventually. Take $\mathcal W=0$, $g>0$, $y_+\ne0$, $y_-=\overline{y_+}$ as in Small mass.

At $x=s z+O(1)$ in complex notation, $z\in\mathcal C_*$ nonzero, put $H=G_z$. Then
$$
                           B_A(x)\ \longrightarrow\ \Pi_{A^H}.       \tag{3}
$$
Indeed the normalized columns tend with $O(1/s)$ errors to $P_j(z)/\|z\|^{d_j}$, of range $A^H$. All singular values beyond that rank are $O(1/s)$, so their **squares** multiplied by $r$ are $O(1/s)$. The positive cluster instead grows linearly after multiplication. A contour separating the two clusters of $D_A$ gives (3) with $O(1/s)$ error locally uniformly on compact principal patches with bounded offsets. Constancy of the rank follows from [Principal orbits](principal_orbits.md). In particular a bounded fluctuation that breaks all the remaining symmetry cannot change (3). If the list is empty, $D_A=0$ and the same statement applies with zero projection.

## 2. The measure formula

Use the constants of [Small mass (2)](higgs_limit.md), the principal $H$, $\mathfrak m=\mathfrak h^\perp$, $a_0=\dim_{\mathbb R}\mathfrak m^H$ and $\mathcal I$ of [Principal orbits (4)](principal_orbits.md). Put $p_0=p_{\mathbf1}(1)$, $\widetilde p_0=\widetilde p_{\mathbf1}(1)$. Both are strictly positive on the even AP box. Then for this modified regulator
$$
 \begin{split}
 \lim_{t\downarrow0} t^m Z_t^{B}[aF]
     &=K_\Lambda\,p_0^m\,\widetilde p_0^{\,2a_0}
         \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^{l-1}
                       \mathcal I(a)\,\mathcal J_{\rm pure}(F),\\
 \mathcal J_{\rm pure}(F)
     &=\int_{H^l}\!dh\ F(h)\mathcal W_g(h)\,p_{\mathfrak h}(h).
 \end{split}                                                       \tag{4}
$$
The same result holds with absolute Pfaffian. The signed denominator is nonzero for sufficiently small $t$ and the relative phase error tends to zero. Here $\mathcal W_g$ is the actual restricted weight. Its normalization and its gaps follow by restriction, with no reconvolution on $H$. The remaining free factor $\widetilde p_0^{\,2a_0}$ is a number for the given box. It cancels exactly in normalized tests.

**Proof.** Use $(L,\chi)$ as odd integration variables, with $\eta=L-B\chi$ for each principal field. The triangular Jacobian is one regardless of the rank of $B$. The domination in [Small mass (6)–(7)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers) goes through verbatim on the bosons. On the odd part divide $L_\lambda$ by the same $1+\sigma_i(v)$ in the real singular basis at the root. The other entries of the skew matrix stay bounded since $\|B\|\le1$, and the same holds for inserted rows with bounded coefficients. The proof uses no determinant of $B$ and no derivative of the singular basis. Thus the same scaled tightness and exclusion of the nonprincipal strata apply. A neighborhood shrinking to the cone origin costs vanishing mass since $m\ge1$.

On a principal patch use [Small mass (8)–(10)](higgs_limit.md#4-normal-integration-on-the-principal-set). Divide only $L_\lambda^{\mathfrak m}$ by $s$ and saturate against the summed matter tangent columns of $T_z+iT_z$ using the positive unitary frame and its negative conjugate. All kinetic entries on the divided rows vanish. The saturated factor is unchanged, $[|y_+|^{4k}D_z^4]^V$. The surviving $H$ Yukawa rows from site offsets pair only with those exhausted tangent columns and disappear. Equation (3) acts on the free exponent that remains. Split the two real modules into fixed and orthogonal parts under **all** of $H$.

* In the unbroken adjoint there is no exhaustion. The shift by $B_{\mathfrak h}\chi$ can be undone, giving the ordinary principal gluino and the independent normalized algebraic Gaussian, including if the gluino matrix has a kernel.
* In the nonfixed part of $\mathfrak m$ the exhausted $L$ and zero limiting $B$ set the principal spinor to zero. There is only the independent algebraic Gaussian. In the fixed part the limiting $B=I$ gives $\widetilde p_0^{a_0}$.
* The whole nonfixed part of $W_{\mathbb C}$ belongs to the exhausted tangent space, since $H$ fixes $N_z$. Its conjugate likewise belongs to the opposite exhausted space. With $B=0$ it contributes only the algebraic Gaussian.
* On $W^H$ the limiting $B=I$ and all the hops are free. The complex dimension of the fixed tangent is $a_0$ since $X\mapsto Xz$ intertwines the complexifications of $\mathfrak m$ and $T_z$. Hence $\dim_{\mathbb R}W^H=m+a_0$. Use [the fixed-space Schur complement](higgs_limit.md#5-chiral-saturation-and-sign-at-complex-d-flat-backgrounds) **before** separating these complex directions. The effective summed-column form is $C D_0/(1-D_0)$, invariant under a unitary change on the positive colors and the conjugate change on the negative colors. Each exhausted fixed direction therefore gives $\widetilde p_0$ and each remaining direction gives $p_0$. This step would be unjustified on the original $C D_0$ alone.

The resulting Pfaffian factor is $p_{\mathfrak h}(h)\widetilde p_0^{2a_0}p_0^m$ times the positive saturated factor, everywhere including at rank loss. It is positive near the identity. The boson and root integrations are those of Small mass and (3) of Principal orbits. This proves (4) including the absolute formula and the phase assertion.

## 3. Which fields the result describes

One can keep the following fields in (4). Use compact patches of $\mathcal M_*$ with smooth local representatives having the indicated common stabilizer $H$. They exist by the slice proof. Work in the tree frames of Small mass. On each such patch use the following readings, with their ordered products.

* Project links to the subgroup coordinates there, and gluinos and their independent partners to $\mathfrak h$. They have the pure $H$ ordered integrals before integration in $\mathcal J_{\rm pure}$. Undo the unit-Jacobian shift on the unexhausted gluino coordinates even with sources present. All pure $H$ gauge-invariant observables can be used in the tree chart.
* The projection of the transported scalar differences $\phi_x-\phi_0$ to $N_z$ is the complex Gaussian $u_x$, $u_0=0$, of [Small mass (9)](higgs_limit.md). In particular the gradient field is the ordinary massless free one with the constant mode discarded. Its law in an orthonormal frame is independent of $z$.
* Project the **summed** matter column in a unitary frame of $N_z$ on the positive chirality and in its conjugate on the negative one. In the limiting integral its skew form is $C D_0/(1-D_0)$, with $m$ copies. It has precisely the free summed-column correlations in the conventions of [Free matter](free_matter.md). The normal scalar and spinor frames may be chosen jointly. The pair of chirality transformations is important if $N_z$ is not the complexification of a real subspace of $W$ in the chosen coordinates.

For these statements fix smooth support in a principal patch first. Take the root coordinate from the nearest projection of $\phi_0/s$ and use the indicated local frames. Apply the same bounded-row congruence as in the proof and use the tree offset bounds for all powers of the scalar differences. Thus the limiting ordered integrals hold with any fixed polynomial of these readings. Exhaust the principal set by compact patches and a partition of unity for bounded frame choices. The excluded contributions are small by the moment estimate and the offset tails, even with the stated sources. Frame transitions act by the normalizer on $H$ data and a unitary on the free normal frame. The resulting laws are invariant under those simultaneous changes, since the plaquette restriction, metric, AP cuts and measures are invariant. An observable requiring a particular chart must still specify its trivialization. These assertions neither prescribe a vacuum at a distinguished value of the moduli nor imply a finite-volume local operator identity away from the limit.

For comparison the **same fields** in the original unfiltered theory give the same free normal factors, with the gauge law of [Principal orbits (4)](principal_orbits.md). This follows by keeping $B=I$ in all four steps. For instance with $SU(d)$ and $1\le f\le d-2$ pairs, $H=SU(d-f)$, $m=f^2$, $a_0=f^2$ by the fixed upper and scalar lower block of the adjoint complement. With one adjoint of a connected compact semisimple group, $H$ is a maximal torus, $m$ the rank and $a_0=0$ by the root decomposition. With a trivial stabilizer $a_0=k$ and (1) retains all auxiliary columns at principal points. Formula (4) then reduces to the original law as required.

[The replay](check_principal_filter.py) checks the fixed-space calculation at a genuinely complex D-flat background and the effect of changing the holonomy. [The soft joint limit](higgs_soft.md) treats a different regime with a prescribed possibly nonprincipal subgroup and **charged** light matter.
