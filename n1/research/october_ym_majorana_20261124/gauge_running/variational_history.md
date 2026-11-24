# The classical action of the compact history at arbitrary terminal field

Human operator Li Botao. OpenAI Codex. Use the physical Wilson plaquette action, the normalized 81-path gauge transitions at a common $g$, the original thermal Wilson gluino, and $j\ge1$ side-three blocks. Write $V_i$ for the number of sites at level $i$, so $V_i=81^{-i}V_0$. All compatible finite periods are allowed with each fine period at least three. The bare mass is $0\le m\le1$; the one-block assertion below also covers the original signed interval. The classical variational recursion is the blocking construction used in the fixed-point-action literature, here evaluated for the stated normalized $SU(2)$ kernel with an adjoint Majorana field. [DeGrand, Hasenfratz, Hasenfratz and Niedermayer](https://arxiv.org/abs/hep-lat/9506030)

For the actual arithmetic mean $M_e(U)$ of the 81 ordered transports, put $a_e=\sqrt{\det M_e}$ and $q_e=\operatorname{tr}(V_e^{-1}M_e)/2$. Start at $A_0=S_W$ and set

$$
A_{i+1}(V)=\min_U\left[A_i(U)+
 4\sum_{\substack{e\\\mathrm{outgoing\ edges}}}(a_e-q_e)\right].       \tag{1}
$$

The minimum exists on each compact fiber. All terms are continuous, gauge covariant before contraction and nonnegative. Induction makes (1) the minimum of the bare action plus every intermediate kernel cost over the whole history. For an outgoing edge at any level the change between $V_e$ and $V'_e$ is at most $4\|V_e-V'_e\|$ in fundamental operator norm, at every input field, hence also after minimization. In particular $0\le A_j(V^-)\le8$ for the [one-edge center flip](center_flip_obstruction.md), since the identity history has cost zero at $V^+$. The complete [gauge history coercivity](../history_scalar/physical_history_coercivity.md) also gives $S_W(V)\le C A_j(V)$ with the same constant independent of depth, by taking $g\downarrow0$ in its deterministic inequality on each history and minimizing.

Let $\rho_j(V,0,0)$ be the true body at zero terminal gluino and zero original sources. The repeated contact is $c_j=(1-3^{-j})/2$ and the common-path gauge factor is $K_0=e^{4/g^2}/Z(4/g^2)$. Then for $0<g\le1$ there is a numerical constant $C$ such that

$$
\left|-g^2\log
 \frac{\rho_j(V,0,0)}
 {c_j^{6V_j} K_0^{4(V_1+\cdots+V_j)}}
      -A_j(V)\right|
\le C V_0 g^2[1+\log(1/g)] .                                      \tag{2}
$$

The constant is independent of the mass in $[0,1]$, the volume, terminal configuration and depth. Volume is measured at the original fine scale. The estimate includes $m=0$ despite exact prior histories with singular lifted matrices. For $j=1$, the [all-compact one-step gap](../wilson/mass_root/one_step_mass.md) also gives (2) for $|m|\le1/2592$.

**Uniform normalized kernel.** If $Z(t)$ is normalized Haar integrated against $e^{t\operatorname{tr}U/2}$, the geodesic cap of quaternion radius $(1+t)^{-1/2}$ about identity has measure at least $8(1+t)^{-3/2}/(3\pi^3)$. On that cap $1-\operatorname{tr}U/2\le 1/[2(1+t)]$. Therefore $0\le t-\log Z(t)\le C+\tfrac32\log(1+t)$, and its derivative is nonnegative. Subtract the values at $t$ and $t a_e$ with $t=4/g^2$. The full dimensionless gauge kernel energy, relative to $K_0$, satisfies

$$
0\le V_g(V_e,U)-4(a_e-q_e)
\le g^2[C+\tfrac32\log(1+4/g^2)].
$$

The [exact repeated Gaussian](../wilson/intrinsic/iterated_cycle_body.md) leaves the normalized Pfaffian of $C[D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)]$ inside the history integral. It is nonnegative on every history for $m\ge0$ and is bounded above by $10^{6V_0}$ by the Wilson norm and the coisometry. These two inequalities give the lower bound on the negative logarithm in (2).

**Lower bound on the measure near an arbitrary minimizer.** Fix a history attaining (1). Restrict each earlier oriented link independently to a geodesic cap of radius $r=g^2$ about its minimizing value, using normalized restricted Haar. The unconditioned product measure of these caps is at least $[8r^3/(3\pi^3)]^{4(V_0+\cdots+V_{j-1})}$. A fundamental Wilson word changes by at most its length times $r$. In a transition the two connectors have length at most eight each, the middle path length three, and the outgoing link length one. The quaternion norm and scalar pairing therefore change by at most $19r$ and $20r$, respectively. The bare action changes by at most $96V_0r$. Since $V_0+\cdots+V_j\le81V_0/80$, the whole classical energy in these caps is at most $A_j(V)+C V_0 r$.

It remains to bound the Pfaffian below on enough of this product set. For a Haar quaternion in any such cap the image of any fixed unit adjoint vector has density at most $3\pi^2/(8r^2)$ relative to uniform sphere measure. Indeed the full Haar disintegration along its stabilizer has uniform circle fibers. A great circle intersects the geodesic cap of radius $r\le1$ in an arc of length at most $2r$: project the center onto the circle plane and use $\cos t\ge\cos r/\|\mathrm{projection}\|$ about the closest point. Divide the fiber fraction $r/\pi$ by the cap volume bound above. Fixed left or right group translations and inversion retain this bound.

Partition each fine period into lengths two and three (every integer at least three is a sum of these). In each disjoint box take the two forward plaquettes in planes $01,23$ at its lower corner. Their edge sets are disjoint and internal. Write $s$ for the smallest singular value of the vertical stack of their two adjoint rotations minus identity. On $s\le r/16$, select the rotation with larger $\|R-I\|$. Its unit axis is moved by the other through chord at most $3r/16$, by the [two-axis argument](../wilson/signed_window/sign.md). Condition on that first plaquette and on all but one edge of the other. The cap bound, the sphere chord-cap area, and a union over the two choices give

$$
\Pr(s\le r/16)\le
    2\frac{3\pi^2}{8r^2}\,\frac{(3r/16)^2}{4}<1/2 .
$$

One can drop the ordering when bounding each of these two events. Identity rotations have probability zero here. Different boxes use disjoint internal variables, so with restricted-Haar probability at least $2^{-V_0}$ every box has $s>r/16$. This statement holds at every compact minimizing history, including a flat fine field.

In such a box let $E_B$ be the sum of the squared covariant differences on its internal edges for any test spinor. Telescoping the two plaquettes bounds $s^2\|\psi_{\rm corner}\|^2\le4E_B$ because their edges are disjoint. Every site is at most eight internal hops away. Transporting from the corner gives $\|\psi_x\|^2\le2\|\psi_{\rm corner}\|^2+16E_B$. There are at most 81 sites, hence the real part of the fine massless Wilson matrix is bounded below by

$$
H_0\ge\frac{r^2}{2\cdot81(2048+16)} I
$$

on the full lattice after restoring the discarded nonnegative differences. This uses the thermal seam in the unitary differences. The true repeated coisometry pin and $m\ge0$ only increase this accretive bound. Every singular value is therefore at least the displayed positive number. Positivity of the oriented Pfaffian gives a lower bound by its $6V_0$-th power. Multiplying this by the cap measure, the joint box probability and the lower gauge weight proves the upper bound in (2). At signed mass and $j=1$, use the first lifted gap directly on the product cap and the positive Pfaffian on its complement.

Thus the original compact history specifies a scalar action that obeys the required rough one-link cost and reproduces the leading logarithm per fine site, including at zero mass. At fixed depth it gives the uniform weak-coupling limit on the whole compact terminal space. Equation (2) allows a logarithmically growing error per fine site in the unscaled log density. Quantitative locality of that error on rough backgrounds and critical signed source normalization are separate requirements for C15.
