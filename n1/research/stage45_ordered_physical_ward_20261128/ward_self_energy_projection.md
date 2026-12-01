# The transverse gluino self-energy contribution to the full thermal Ward ratio

At the pinned separation \(t=N/3\), the complete transverse nonzero-momentum **gluino self-energy subdiagram** contributes
\[
 \alpha_*\partial_m\mathfrak m_N^{(0)}(m)
       +O_M\!\left(\frac{1+\log N}{N}\right)
 =\alpha_*+O_M\!\left(\frac{1+\log N}{N}\right)
 \tag{1}
\]
to the relative order-\(g^2\) coefficient of the original two-contraction Ward quotient, uniformly on \(|m|\le M/N\). Here \(\alpha_*\) is the certified [transverse Wilson Schur coefficient][thermal]. The external \(\chi,S_0,T_0\) source tensor can retain the full [compact ordered harmonic term][ordered]. The result includes both spin traces and order of the original central difference.

This calculation is for a specified term of the formal transverse Gaussian expansion. It fixes that term's coefficient with the canonical B08 source and denominator. It does not assign it to a Taylor coefficient of the full compact running-coupling integral, nor does it control the other one-loop source and gauge diagrams.

## The internal Wilson insertion

Use periodic gauge momenta \(q\ne0\) on the fine torus and antiperiodic fermion momenta \(p\). Let \(h=N^{-1}\) and \(L_N=1+\log N\). The transverse gauge field has covariance \(\widehat q^{-2}\Pi(q)\) independently in each adjoint color, where \(\Pi(q)\) is the midpoint transverse projector. Write \(D_W(\exp(gA),m)=D_0+gD_1+g^2D_2+\cdots\) and \(G_0=D_0^{-1}\). The exact self-energy matrix in this Gaussian sector is
\[
 \Sigma_N(p,m)=\mathbb E (D_2-D_1G_0D_1)_{p,p}.
 \tag{2}
\]
The \(D_1,D_2\) are the derivatives of the original Wilson links, with no continuum vertex replacement. As in [PR 183, equation (4)][thermal], for a gauge Fourier mode of color \(a\) the spin part of the incoming vertex is
\[
 V_\mu(p,q)=-i\sin(p_\mu+q_\mu/2)+\gamma_\mu\cos(p_\mu+q_\mu/2),
\]
and its color part is the adjoint cross product \(L_a\). The return vertex has the same half-angle and the conjugate gauge coefficient. The two contractions in (2) are the tadpole and the internal pair between the two linear Wilson vertices. In the full two-source Wick expansion this means the pairing that contracts the external linear clovers to each other and the internal gauge factors on the fermion line to each other. Contractions connecting an external clover to a fermion vertex are different diagrams.

Inserting (2) in the propagator has sign \(-G_0\Sigma_N G_0\), by the exact quadratic inverse expansion. Thus a scalar matrix \(\alpha I\) in (2) has the same effect as \(\alpha\partial_m\) on the entire Gaussian source pair in the fixed normalization. This statement uses the normalized Gaussian pair. The vacuum insertion multiplying it cancels with the scalar normalizer derivative.

Let \(|p|\) denote the distance of a centered torus momentum to the origin. For \(|m|\le Mh\), all thermal inverses obey \(\|G_0(p,m)\|\le C_M/|p|\). Near the origin the squared sine term gives the bound regardless of the scalar mass sign. Away from the origin the Wilson term keeps the doublers nonsingular for all sufficiently large \(N\). The midpoint vertices and their first two external momentum derivatives are uniformly bounded. The following estimates hold for \(E_N(p,m)=\Sigma_N(p,m)-\alpha_* I\), with a bar indicating centered momenta across Brillouin boundaries:
\[
 \begin{split}
 \|E_N(p,m)\|&\le C_M(|p|+h)L_N,\\
 \|\Delta_\nu E_N(p,m)\|&\le C_M hL_N,\\
 \|\Delta_\nu^2 E_N(p,m)\|&\le C_M h .
 \end{split}
 \tag{3}
\]
Here \(\Delta_\nu\) is the unrescaled forward step by \(2\pi/N\) on the momentum grid. The estimates include the temporal seam in the propagators.

To prove the difference bounds, the inverse identity at adjacent points gives \(O(h/|p|^2)\) for the first difference and \(O(h^2/|p|^3)\) for the second. Adjacent distances are comparable because every antiperiodic momentum has modulus at least \(\pi h\). The first difference on the internal line is bounded in the loop by
\(C h\sum_{q\ne0}h^4(|q|^2|p+q|^2)^{-1}\).
Cauchy–Schwarz reduces this to the fourth-power inverse sums on the periodic and antiperiodic grids, each \(O(L_N)\) by four-dimensional shell counting. For the second difference the inverse factor is bounded by \(C h^2|p+q|^{-3}\). The product \(|q|^{-2}|p+q|^{-3}\) is at most \((2/5)|q|^{-5}+(3/5)|p+q|^{-5}\); each mesh sum has order \(h^{-1}\). Vertex and tadpole differences have the same or better bounds from their smoothness. These arguments never interpolate through a zero internal thermal mode.

At \(p_h=(\pi h,0,0,0)\), compare the discrete loop with its infinite-volume value at \(p=m=0\). The \(O(h)\) neighborhood of the singularity has contribution \(O_M(h)\) by the local inverse bound and its finite set of grid points. Elsewhere the external momentum and mass variations cost \(O_M(h)|q|^{-4}\) after the two inverse resolvent factors. A first-derivative Riemann comparison for the infinite-volume integrand costs at most \(C h L_N\): its derivative is bounded by \(C |q|^{-4}\) away from the \(O(h)\) singular cells, and the integrand in those cells is bounded by \(C|q|^{-3}\). The result is \(\|E_N(p_h,m)\|\le C_M hL_N\). At the infinite-volume point the Wilson first-order scalar vertex on the constant external leg is killed by \(\Pi(q)\widehat q=0\). The skew inverse part is odd in \(q\) and integrates to zero. The remaining Clifford and color traces give the full scalar matrix \(\alpha_*I=(2G_0^{\rm lat}+4I_W)I\) computed in [PR 183][thermal]. Here \(G_0^{\rm lat}\) is that paper's scalar gauge integral. Telescoping from \(p_h\) on shortest momentum-grid paths proves the first line of (3).

## Mixed-time estimate and canonical source scaling

The nonconstant insertion on the fermion line is \(A(p)=G_0(p,m)E_N(p,m)G_0(p,m)\). At fixed spatial momentum \(k\), write \(A_t(k)=N^{-1}\sum_{p_0}e^{ip_0t}A(p_0,k)\). We claim uniformly in \(k\) and in times \(t=sN+O(1)\) with \(s\) in a fixed compact subinterval of \((0,1)\),
\[
 \|A_t(k)\|\le C_M L_N,\qquad
 \|\partial_t^c A_t(k)\|\le C_M h L_N.
 \tag{4}
\]
For the first, the inverse estimates and (3) give
\(\|\Delta_0 A(p)\|\le C_M hL_N |p|^{-2}\).
Summation by parts in the temporal Fourier grid uses the fixed factor \(1-e^{2\pi i t/N}\), bounded away from zero on this time interval. The sum of \(h^2|p|^{-2}\) on the temporal grid is bounded by a constant, because the smallest temporal distance is \(\pi h\). This proves the first bound.

For the derivative use \(B(p)=i\sin p_0 A(p)\). The first and second differences of \(i\sin p_0\) are bounded by \(Ch,Ch^2\). Applying the product rule to the two inverses and (3) yields
\[
 \|\Delta_0^2 B(p)\|\le C_M(h^2 L_N |p|^{-2}+h|p|^{-1}).
\]
In particular the term with \(\Delta_0^2 E_N\) uses \(i\sin p_0\,G_0^2=O(|p|^{-1})\), and the other terms use the first two difference bounds for \(G_0\). The temporal sum of this right side is \(O_M(L_N)\). Two temporal summations by parts, with the \(h\) factor from Fourier normalization, prove the second estimate of (4). Both steps are valid on the antiperiodic grid, since \(t\) is an integer and consecutive Fourier indices are cyclic modulo \(N\).

The exact two-clover covariance after the spatial sink sum pairs opposite spatial momenta. Its time factor \(\mathcal K(t,k)\) for each field-strength plane pair obeys
\[
 \|\mathcal K(t,k)\|\le C h(1+N|k|)^b e^{-cN|k|},\qquad
 \|\partial_t^c\mathcal K(t,k)\|\le C h^2(1+N|k|)^b e^{-cN|k|}.
 \tag{5}
\]
For \(k\ne0\) these follow from the complete clover formulas and periodic winding kernel in the [ordered calculation][next]. The electric–magnetic kernels have one temporal derivative and one shifted spatial momentum factor and satisfy the same bounds. The zero-spatial-momentum electric covariance is constant at separated times, and the compact harmonic addition is likewise a time constant of order \(h\). Thus (5) includes both. The energy has a fixed lattice gap for spatial modes outside a small Brillouin neighborhood.

For each scalar source, insert \(-A_t(k)\) in its fermion line and multiply by the corresponding complete clover tensor. The spatial Fourier normalization \(N^{-3}\), the \(h\) in (5), and the summable mode weights give an \(O_M(L_N)\) remainder in every \(N^4 c_i^{(0)}\). For \(s_i,\tau_i\) use the exact central-product identity with the average of the two shifted factors multiplying the difference of the other factor. Equations (4) and (5) then give an \(O_M(L_N)\) remainder in each \(N^5 s_i^{(0)}\) and \(N^5\tau_i^{(0)}\). This estimate uses all spin and color factors and both original separated time shifts. All of them are bounded finite-dimensional Clifford factors.

## Projection onto the original Ward quotient

In the canonical scaled vector of pairs \(C=N^4 c^{(0)}\), \(S=N^5 s^{(0)}\), \(T=N^5\tau^{(0)}\), the ratio \(N\mathfrak m_N^{(0)}\) is \(-\det(S,T)/\det(C,T)\). On \(|m|\le M/N\) its ordered denominator has a uniform strictly positive lower bound by the [full physical mass-window computation][window]. The three pairs are uniformly bounded. Therefore the derivative of this quotient as a function of the six scaled channels has a fixed finite bound on the ordered values.

The constant part of (2) gives exactly \(\alpha_*\partial_m\) under this derivative. The nonconstant part contributes \(O_M(L_N)\) to the coefficient of the scaled ratio, by (4)–(5). Dividing by \(N\) gives the first equality of (1). The ordered reference satisfies \(\partial_m\mathfrak m_N^{(0)}(m)=1+O_M(N^{-1})\) on the physical mass window, by its finite-spacing pole correction, giving the second equality. At order \(g^2\) this branch thus enters the Ward mass with the sign of a positive Wilson self-energy, consistent with a negative additive bare shift.

The remaining full coefficient includes contractions between a clover and a fermion vertex, gauge corrections to the external pair, and nonlinear clover and action vertices. The fixed-period compact logarithmic and fractional toron sectors also require a separate definition and subtraction to recover a perturbative coefficient of the actual unconditioned law. Estimate (1) isolates the mass-relevant fermion-line term and removes its nonscalar momentum-dependent part at the required projected scale.

[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md
[ordered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[window]: ordered_ward_physical_window.md
[next]: ordered_ward_next_coefficient.md
