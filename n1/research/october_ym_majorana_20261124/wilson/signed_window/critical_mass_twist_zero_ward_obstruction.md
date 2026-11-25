# A nonflat Wilson twist crossing with zero Ward rows and an invertible thermal seam

For Li Botao, OpenAI Codex. On every sufficiently large even cubic torus take the original $SU(2)$ Wilson action, real scalar mass and adjoint gluino at $\beta=4\log N/K$, $K>0$. There exist configurations with $E/V=O(1/\beta)$ and a strictly negative real mass $w_*$ satisfying
$$
          b_{\rm val}/\beta<-w_*\le C/\beta
$$
for any fixed $0<b_{\rm val}<b_{\rm pole}$. They pass the [strict-subpole half-plane box tests](critical_mass_signed_half_plane.md) for any fixed pair of admissible margins after the construction constant is chosen. At $w_*$ there is an exact periodic-twist zero with an extended period-two eigenmode. At the original antiperiodic thermal seam there is no zero at **any** real mass. Every original clover Ward row, including both ends of both split currents, vanishes identically on these configurations.

**Spatial links and clover.** Use the three unit imaginary quaternions $u_j$, $j=1,2,3$, as the generators of the spatial link choices, and let
$$
 U_0(x)=I,\qquad U_j(x)=A_j^{(-1)^{x_j}},\qquad
 A_j=\exp(tu_j),\qquad t=L\beta^{-1/4}
$$
with fixed $L>0$. Time translations and reflections about any coordinate site hyperplane preserve the entire configuration, with oriented links pulled back by the reflection. Indeed at coordinate $x_j$ either outgoing move along the positive or negative $j$ direction uses $A_j^{(-1)^{x_j}}$. Every clover $F_{ij}(x)$ changes sign when the $i$ axis is reflected about $x$ while its base point and color frame are fixed. The four clover leaves are permuted with reversed orientation. Hence every spatial clover is zero, and every temporal face is flat. The individual spatial plaquettes are generally nonidentity: they are commutators of $A_i^{\pm1}$ and $A_j^{\pm1}$, of adjoint chord $O(t^2)$ and fundamental defect $O(t^4)$. In particular $E/V\le Ct^4$. The [original Ward probes](../mass_root/separated_point_split_ward_mass.md) use only these clovers, including after parallel transport, so $\chi$, its magnetic spectator, $S_\mu$, $T_\mu$ and both current divergences vanish as Grassmann polynomials on this field. All their undivided coefficients and projections on every valence eigenspace are zero.

**Uniform energy on each internal box.** At each site in a rectangular spatial box of all side lengths at least two choose, on each of the three axes, one nearest neighbor inside the box. For each pair of these directions the four-step based plaquette remains inside. Its holonomy is the commutator of $A_i^{\sigma_i}$ and $A_j^{\sigma_j}$ with $\sigma_i=(-1)^{x_i}$ independently of which of the two inward directions was chosen. Uniformly in the signs the holonomy equals $I+t^2\sigma_i\sigma_j[u_i,u_j]+O(t^3)$ in the fundamental representation. The three infinitesimal commutators are nonzero multiples of three independent orthogonal imaginary quaternion units. On the complex adjoint triplet the corresponding infinitesimal rotations have trivial common kernel, since a vector fixed by rotations about two perpendicular axes is zero. Compactness of the triplet unit sphere and the finite sign choices give
$$
 \sum_{i<j\;\mathrm{spatial\ axis\ pairs}}
 \| (\operatorname{Ad}U_{ij}(x)-I)v\|^2\ge c t^4\|v\|^2
$$
for all sufficiently small $t$, uniformly in $x$. Telescoping a covariant spinor around each four-step loop bounds the left side with $v$ equal to the site value by a constant times the sum of its squared covariant differences on those internal bonds. On summing over roots, every bond occurs at most a fixed number of times because every loop is elementary. This proves $W_{\rm box}\ge c' t^4 I$ for the internal Wilson half-Laplacian, with spin acting as identity. Time slices may be summed and the nonnegative temporal bonds added. Scalar seam phases cancel on each loop. In particular choosing $L$ sufficiently large gives the fixed internal threshold $b_1/\beta$ with strict margin on every mesobox. All shifted squared-Dirac forms used in the signed theorem are nonnegative additions, so every such box is unmarked.

**An exact periodic zero.** On the spatially period-two Bloch fiber with no extra cell phase, each covariant shift $T_j$ obeys $T_j^2=I$, since the two consecutive links multiply to identity. As these shifts are unitary, $T_j=T_j^*$. All spatial Clifford derivative terms vanish identically on this fiber. At temporal momentum zero the complete periodic Wilson matrix therefore restricts to $W_s+wI$, where $W_s$ is its spatial half-Laplacian. Its least eigenvalue $\lambda(t)$ on the spatial color cell obeys $c't^4\le\lambda(t)\le C't^4$. For the upper bound take constant color $v$ in a site frame built by transporting from one vertex of the $2^3$ cell in fixed coordinate order; assign the same frame at every period-two image. In these frames each bond differs from identity by $O(t^2)$: the two paths differ by a bounded number of exchanges of $A_i^{\pm1}$ with $A_j^{\pm1}$, each of norm $O(t^2)$, and a double step cancels exactly. The covariant Dirichlet sum of this trial is at most $C't^4$ times its norm squared. The lower bound is the preceding internal box inequality, or its translated sum on the periodic lattice. At $w_*=-\lambda(t)$ every ground eigenvector in this cell tensored with a constant time mode and a spin vector is an exact periodic Dirac zero. Repetition of its normalized cell values over the volume gives maximum site norm at most $C/\sqrt V$. Increasing the fixed $L$ if necessary ensures $-w_*>b_{\rm val}/\beta$.

The twist family's nonzero endpoint index holds on precisely these fields. For any reference $\delta_N\le1$ with $\delta_N/t^2\to\infty$, uniformly along the path taking $t$ down to zero the maximum adjoint plaquette chord is $O(t^2)$. The [uniform reference gap](critical_mass_twist_chern_crossing.md) at $-\delta_N$ remains positive for all twists along that path. Its negative bundle thus has the same integrated second Chern character as the free family, of absolute value three.

**Physical thermal seam.** Let $p_0=(2l+1)\pi/N$ enumerate the antiperiodic temporal momenta. Static links and $U_0=I$ give
$$
 \gamma_0D_{w}(p_0)=
 \gamma_0[D_s+w+(1-\cos p_0)I]+i\sin p_0\,I.
$$
The first term is Hermitian at every real $w$ because $\gamma_0D_s\gamma_0=D_s^*$, also at any chosen unitary spatial twists. Consequently
$$
                 s_{\min}(D_w)\ge\sin(\pi/N)>0
$$
for every real $w$ and even $N$. With the original periodic spatial seams, the preceding cell eigenvector at $p_0=\pi/N$ attains this lower at $w=-\lambda(t)-(1-\cos(\pi/N))$, and gives a singular value $2\sin(\pi/(2N))$ at the exact periodic-root mass $w_*$. Thus even a delocalized crossing carrying zero clover overlaps can produce a physical-resolution singular pair while the physical thermal matrix stays invertible throughout the full real mass axis.

At each fixed cutoff the strict box and endpoint gaps persist on an open neighborhood. The uniform-in-real-mass physical seam lower persists at half its value by making the hopping perturbation norm smaller than $\sin(\pi/N)/2$. The index then still forces a true zero at some twist and intermediate bare mass, outside the strict subpole half-plane. The finitely many clover row maps can be made arbitrarily small on such a neighborhood, which has positive Haar measure. These explicit fields and neighborhoods give no lower bound on their relative Wilson probability along refinement; the obstruction established here concerns an inference from the twist index and box hypotheses alone.
