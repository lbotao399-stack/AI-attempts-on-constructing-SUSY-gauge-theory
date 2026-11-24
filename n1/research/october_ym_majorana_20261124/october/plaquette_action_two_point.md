# The centered two-point function of the original Wilson plaquette action

At each fine site $x$, let $E_x$ be the sum of $1-\operatorname{tr}_{\mathbf2}U_P/2$ over its six positively oriented elementary faces, all based at $x$. Use the original Wilson energy $E=\sum_{x\;{\rm sites}}E_x$ and the original coefficient $\beta$. Write $\langle AB\rangle_c=\langle AB\rangle-\langle A\rangle\langle B\rangle$. At any fixed physical period of a submitted October SU(2) family, with refinement index $m$ and lattice side $\ell_m$, the ordered limits in fine lattice units are
$$
 \lim_{R\to\infty}R^8\lim_{m\to\infty}\beta^2
            \langle E_0 E_{R e_0}\rangle_c=\frac9{\pi^4},\qquad
 \lim_{R\to\infty}R^8\lim_{m\to\infty}(\log\ell_m)^2
            \langle E_0 E_{R e_0}\rangle_c=\frac{81}{121}.          \tag{1}
$$
Here $e_0$ is the temporal unit lattice displacement and $R$ is a positive integer. The first equality holds also on the signed Wilson–Majorana window at $\beta=4\log N/K$, uniformly in its allowed mass choices. For the second normalization the coefficient on that sequence is $9K^2/(16\pi^4)$.

**Elementary fields.** The [selected lattice calculation](selected_lattice_curvature.md) and the [signed reflection calculation](../wilson/signed_window/rooted_plaquette_reflection.md) give the joint limiting plaquette vectors $G_P$, three independent colors with one-color curl projection $\Pi$. At fixed plaquettes $\beta(1-q_P)$ converges jointly in every moment to $|G_P|^2/2$, $q_P=\operatorname{tr}_{\bf2}U_P/2$. For the pure law the moment assertion follows directly from the same positive temporal Wilson-kernel bound at half stiffness (set the Fock weight to identity) and permutation symmetry of the four axes. Thus expectations of the products in (1) converge at each fixed $R$. Write $C_{IJ}(x)$ for the one-color matrix element of $\Pi$ from a face in plane $J$ at the origin to a face in plane $I$ at $x$. Wick contraction of the two centered squares gives exactly
$$
 \lim_{m\to\infty}\beta^2\langle E_0E_x\rangle_c
       =\frac32\sum_{I,J\;{\rm positive\ face\ orientations}} C_{IJ}(x)^2 .
                                                                    \tag{2}
$$
The factor is the product of three colors, two cross-contractions and the two coefficients $1/2$.

**The six orientations.** The lattice Fourier matrix is exterior multiplication by $(e^{ip_\mu}-1)_\mu$ times its Hermitian adjoint, divided by $\sum_{\rho\;{\rm axes}}|e^{ip_\rho}-1|^2$. Near zero its degree-zero part is exterior multiplication by $p$ followed by contraction with $p$, divided by $|p|^2$ in the Euclidean metric. The difference and each derivative of order $j$ are bounded by $C_j |p|^{1-j}$ near zero. For completeness, on a smooth dyadic shell of radius $s$ the Fourier remainder at $R e_0$ is bounded by $C_M s^5(1+Rs)^{-M}$ by integration by parts in $p_0$. Summing first over $s\le1/R$ and then over $s>1/R$ with $M>5$ gives $C R^{-5}$. Away from zero smooth periodic parts decay by arbitrarily many integrations by parts. The degree-zero homogeneous symbol away from the origin can be evaluated using the Fourier kernel of $|p|^{-2}$, $1/(4\pi^2 |x|^2)$. Its normalization follows by integrating its outward negative normal derivative over a three-sphere of area $2\pi^2 |x|^3$. Inserting the smooth cutoff at low momentum changes its off-origin large-distance inverse transform by $O(R^{-M})$ for each $M>4$: the high-frequency symbol after $M$ derivatives is integrable, distributionally.

At $x=Re_0$ the negative second derivatives of this kernel are diagonal with entries $-3/(2\pi^2 R^4)$ in the temporal direction and $1/(2\pi^2 R^4)$ in each spatial direction. In the plaquette projection a diagonal face component adds the two entries in its plane. Distinct planes have an off-diagonal derivative or no term. Therefore
$$
 C_{IJ}(Re_0)=
 \frac{1}{\pi^2R^4}
 \begin{cases}
  -1 & I=J\text{ contains the temporal direction},\\
   1 & I=J\text{ is spatial},\\
   0 & I\ne J
 \end{cases}
 +O(R^{-5}).
$$
Substitution in (2) gives $\tfrac32(3+3)/\pi^4=9/\pi^4$. The [kernel-checked fixed-volume running slope](PhysicalScale.lean) then gives $(9/\pi^4)(3\pi^2/11)^2=81/121$. Both limits first remove the lattice cutoff at fixed $R$ in lattice units. Equivalently there exists a sequence of diverging integer radii bounded by $\sqrt{\ell_m}$ on which (1) holds, by diagonal selection, so the physical separation still shrinks. The [selected continuum stress trace](su2_dimension_and_trace.md) has its own lattice insertion and its own short-distance theorem. The equality of its logarithmically normalized numerical amplitude to the first constant in (1) is the Wick normalization comparison in [the submitted leading-trace exercise](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/LeadingTrace-20261028.lean). Equations (1)–(2) evaluate the elementary lattice action itself.
