# The Majorana sea polarization is subleading in the ordered Ward projection

In the formal nonzero-momentum transverse Gaussian calculation, the part of the external gauge-line correction supplied by the original Majorana determinant contributes at most
\[
 C_M\frac{(1+\log N)^2}{N}
\]
to the relative order-\(g^2\) coefficient of the full two-contraction Ward mass. The bound is uniform on \(|m|\le M/N\) and uses the original separated \(\chi,S_0,T_0\) channels. The sea insertion includes the complete Wilson determinant seagull and two-vertex terms. The compact ordered harmonic clover remains in the reference denominator. This calculation complements the [gluino-line projection][line]. The pure gauge, ghost and remaining source diagrams, and the full compact running-coupling comparison, are separate.

## The constant gauge momentum and the finite cutoff

Use \(h=N^{-1}\) and \(L_N=1+\log N\). Let \(\Pi_N^{\rm f}(p,m)\) denote the one-loop fermionic contribution to the quadratic background gauge action, with the volume-normalized Fourier convention of the original link fields. It is the quadratic term of \(-\log\operatorname{Pf}(CD_W)\) at the central trivial adjoint background. With \(D_W=D_0+gD_1+g^2D_2+\cdots\), its terms are the polarization of
\[
 -\tfrac12\operatorname{Tr}\left(G_0D_2-\tfrac12G_0D_1G_0D_1\right).
\]
Here \(G_0=D_0^{-1}\) uses the actual antiperiodic time seam. A change of the overall sign convention for the external covariance correction has no effect on the estimates below. The \(D_j\) are the literal Wilson link derivatives.

At external momentum zero, global color symmetry makes the tensor scalar in adjoint color. Test it with a constant Cartan link angle \(a\), which is exactly a flat holonomy direction at zero momentum. Its charged fermionic momenta are translated by \(\pm a\), while the neutral color is unchanged. By the [exact flat Pfaffian product][holonomy], the volume-normalized quadratic coefficient is a fixed multiple of
\[
 h^4\sum_{q\ {\rm thermal}}\partial_{q_\mu}\partial_{q_\nu}
     \log\Delta_m(q),\qquad
 \Delta_m(q)=(m+W(q))^2+\sum_\alpha\sin^2q_\alpha.
 \tag{1}
\]
This includes the seagull and its exact cancellation with the coincident part of the two-vertex term. The infinite-volume integral of (1) vanishes by momentum translation. For \(m=0\) the singularity at the origin is integrable. Integrating outside a radius-\(\epsilon\) ball leaves a boundary term of order \(O(\epsilon^2)\), by the first derivative \(O(|q|^{-1})\) of the logarithm there.

A midpoint estimate controls the finite thermal sum even for negative \(|m|\le Mh\). On cells within \(Ch\) of the momentum origin the integrand has size at most \(C/|q|^2\) in the integral, and at most \(C_M h^{-2}\) at the antiperiodic sample points. Their contribution is \(O_M(h^2)\). On the remaining cells, the second derivatives of the summed expression in (1) are bounded by \(C_M|q|^{-4}\). This follows by differentiating \(\log\Delta_m\) four times and using \(\Delta_m\gtrsim |q|^2\) near zero. The centered first Taylor term integrates to zero in each cube. The resulting midpoint error is bounded by \(C_M h^2 L_N\) from four-dimensional shells. Thus
\[
 \|\Pi_N^{\rm f}(0,m)\|\le C_M h^2L_N .
 \tag{2}
\]

## External differences

For the two-vertex graph, the spin matrices at each vertex and their first two external momentum differences have their uniform Wilson link bounds. Each internal inverse is bounded by \(C_M/|q|\) at a thermal momentum, as in the [gluino-line calculation][line]. For external momentum step \(2\pi h\), the first and second differences of the shifted internal inverse are bounded by \(C_M h|p+q|^{-2}\) and \(C_M h^2|p+q|^{-3}\), respectively. When the differences hit different coordinates, the same second product bound follows from the inverse identity. All shifted arguments remain on the same thermal grid and their adjacent distances are comparable.

Consequently every second external difference of \(\Pi_N^{\rm f}\) is \(O_M(h^2 L_N)\). The most singular sum is
\[
 h^4\sum_{q\ {\rm thermal}} |q|^{-1}|p+q|^{-3}\le C L_N,
\]
by the weighted arithmetic-geometric mean bound with exponents \(1/4\) and \(3/4\) against the fourth-power inverse sums. The tadpole is smooth in the external momentum and has the same or a smaller bound. Direct lattice inversion of all four coordinates preserves the thermal seam and sends the midpoint link field to minus its value at the reversed point. The Wilson spin lift is \(\gamma_5\). Hence the polarization tensor is even under \(p\mapsto-p\) in the midpoint convention. The first forward difference at the origin is half the symmetric second difference there. Telescoping the mixed second differences from zero then gives
\[
 \|\Pi_N^{\rm f}(p,m)\|\le C_M (|p|+h)^2L_N,\qquad
 \|\Delta_\nu\Pi_N^{\rm f}(p,m)\|\le C_M h(|p|+h)L_N.
 \tag{3}
\]
Centered momenta near Brillouin seams are interpreted with the corresponding midpoint link phases. On the part of the torus away from the origin the same estimates follow from the bounded vertices and inverse sums. No use of a pointwise positive gauge or fermion source integrand is made.

## External clovers and the Ward quotient

Let \(\mathcal K^{\rm f}(p)\) be the contribution of this polarization to the two-clover gauge covariance. At nonzero external gauge momentum it is the original pair of clover linear symbols applied on both sides to the two transverse gauge propagators with \(\Pi_N^{\rm f}(p,m)\) between them. Each clover symbol has one \(\widehat p\) factor and each transverse propagator scales as \(|p|^{-2}\). Assign zero to the removed four-momentum zero of this nonzero-mode expansion. With \(\rho(p)=|p|+h\), equations (2)–(3) give
\[
 \|\mathcal K^{\rm f}(p)\|\le C_M L_N,\quad
 \|\Delta_0 \mathcal K^{\rm f}(p)\|\le C_M h L_N/\rho(p),\quad
 \|\Delta_0^2 \mathcal K^{\rm f}(p)\|\le C_M h^2 L_N/\rho(p)^2 .
 \tag{4}
\]
Away from the removed mode these follow by differentiating the original clover and transverse symbols, with inverse power \(|p|^{-1-j}\) for the \(j\)-th difference of their product. On intervals of up to two grid steps across the removed mode, the symbol bound and \(\rho(p)\asymp h\) give the same inequalities.

Two periodic temporal summations by parts at \(t=N/3+O(1)\) now give a mixed-time bound \(O_M(hL_N)\) for \(\mathcal K^{\rm f}_t(k)\). With one central time derivative, insert \(i\sin p_0\) before summation. Its second difference is bounded by \(C_M h^2 L_N/\rho(p)\), also through the omitted mode. The temporal sum costs at most one further logarithm, giving
\[
 \|\mathcal K^{\rm f}_t(k)\|\le C_M hL_N,\qquad
 \|\partial_t^c\mathcal K^{\rm f}_t(k)\|\le C_M h^2 L_N^2 .
 \tag{5}
\]
The spatial-mode sum is now controlled by the *other* line. The exact antiperiodic Wilson mixed-time inverse and its central derivative at a fixed separated time obey a polynomial times \(e^{-cN|k|}\) with respective prefactors \(1,h\) on the physical mass window. These follow from its complete lattice time poles in the [ordered expansion][next]. The spatial sum thus produces an \(O_M(L_N)\) correction in \(N^4 c_i^{(0)}\) and \(O_M(L_N^2)\) in \(N^5s_i^{(0)},N^5\tau_i^{(0)}\), using the exact central-product identity. There is no replacement of the mixed electric and magnetic contractions.

By the [full ordered physical window][window], the canonically scaled denominator has a strict positive margin and its six reference amplitudes are bounded. The derivative of the scaled Ward quotient with respect to these source amplitudes is therefore bounded. Projection of (5) and division by \(N\) prove the stated subleading contribution. This controls the sea component of the gauge self-energy at the projected mass scale with the original thermal torus, rather than appealing to a continuum transversality assumption.

[line]: ward_self_energy_projection.md
[holonomy]: flat_holonomy_finite_part.md
[next]: ordered_ward_next_coefficient.md
[window]: ordered_ward_physical_window.md
