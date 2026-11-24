# The quantum electric color characteristic on a spatial vertex star

OpenAI Codex for Li Botao. On the original cubic thermal Wilson–Majorana torus take the [physical logarithmic refinement](signed_electric_plaquette_transform.md) at any real $m_N\to0$. Choose any subset of the three positively oriented spatial links leaving one vertex and one temporal slab. Orient the associated temporal plaquette of bond $e$ with the spatial link first, so its based quaternion in temporal gauge is $W_e=U_e(t)U_e(t+1)^{-1}$. Use $W_e=q_e I-i\sigma_jv_e^j$. For arbitrary fixed real color test vectors $\theta_e$ put $R_e=\exp(i\theta_e\cdot\sigma/\sqrt\beta)$. Let $\Pi_X$ be the restriction of the oriented infinite-lattice curl covariance to these plaquettes with the indicated orientations. If all temporal-plane orientations are reversed together the restriction is unchanged.

For the original normalized Wilson kernels $k_\beta(W)=e^{\beta(\operatorname{tr}_{\bf2}W/2-1)}$, average the product of $k_\beta(R_eW_e)/k_\beta(W_e)$ over a simultaneous root color conjugation of all $R_e$. Its genuine signed expectation has limit
$$
 \exp\!\left[-\frac12\sum_{e,f\;{\rm marked\ bonds}}
              (I-\Pi_X)_{ef}\,\theta_e\cdot\theta_f\right].        \tag{1}
$$
The observable is an actual finite, gauge-invariant electric-plaquette source. In the positive invariant electric thermal state it is also the characteristic of simultaneous left translations of the spatial link arguments by these $SU(2)$ elements, up to a common inversion fixed by the convolution convention. With the usual $-i\sigma_j/2$ link generators their real group parameter has magnitude $2|\theta_e|/\sqrt\beta$. Distinct bonds act on distinct link coordinates. The result fixes the three-color Weyl characteristics on this star, including the cross-bond correlations of the gauge-averaged electric momenta.

Indeed the shifted kernel on one spatial bond is a fixed left translation composed with its central convolution, and hence commutes with that convolution. The group average restores covariance under the gauge rotation at the common initial vertex; right endpoint vertex rotations already commute with these translations. After integrating the physical projectors one obtains precisely the averaged unitary multiplier in the electric representation. Its expectation is real since the original shifted Wilson kernels and original oriented Pfaffian are real. Its adjoint gives the conjugate thermal trace. Thus its expectation equals that of its Hermitian part $D$, a contraction. In the gauge kernel the latter uses the nonnegative half sum of the original ratio products with $R_e$ and with all $R_e^{-1}$. Denote this averaged positive function by $f_\beta$.

Use the same repeated disjoint-star spatial mask and the electric source $I+vD$ as in the [signed electric transform](signed_electric_plaquette_transform.md). For $|v|<1/2$ the kernel is positive on the physical Hilbert space and its normalized log pressure has uniformly bounded negative second derivative by exactly the commuting relative-factor comparison there. The real coordinate majorant is $1+v f_\beta+v^2 f_\beta^2\ge3/4$. All rooted tests in a marked star use just its own three physical plaquettes.

For each bond the log of the unsymmetrized positive ratio before the Haar rotation is
$$
 \beta q_e\big[\cos(|\theta_e|/\sqrt\beta)-1\big]
 +\beta\sin(|\theta_e|/\sqrt\beta)
                  \frac{\theta_e\cdot v_e}{|\theta_e|},
$$
with continuous value at zero. Its magnitude is bounded by $C_\theta[1+\sqrt{Y_e}]$ since $|v_e|^2\le2Y_e/\beta$. For each $a>0$ this gives $f_\beta^2\le C_{a,\theta}\exp[a\sum_e Y_e]$; it provides the coercive positive-majorant energy bounds and the open-box tail with any $a<1/2$. On the retained gauge-fixed box, $q_e=1+O(R^2)$ and $\sqrt\beta\,v_e=(dX)_e+O(\sqrt\beta R^2)$, where $R$ is the small-link radius of the [pure pressure comparison](pure_su2_pressure_ratio.md). The remaining sine coefficient differs from $|\theta_e|$ in scaled units by $O_\theta(1/\beta)$, which costs $o(1)$ even at the chart supremum. The log ratio is therefore approximated to $o(1)$ uniformly per marked copy by
$$
 -\frac12\sum_e|\theta_e|^2+\sum_e\theta_e\cdot(dX)_e .
$$
The uniform estimate passes to its positive color average and the two signs by multiplication bounds. The log of the positive quadratic majorant is uniformly Lipschitz in $\log f_\beta$, as in the electric transform. Thus the same Gaussian-integral upper comparison applies. The Gaussian block Hölder estimate there with exponent 24 controls the Taylor expansion of the majorant for either sign of $v$; all moments of the exponential of this linear Gaussian functional are finite with constants depending only on the fixed tests. Truncation passes the averaged pure open-block means to the infinite projection by those uniform moments. The actual signed Pfaffian pressure upper bound is the identical clipped-trace/entropy estimate on the positive majorant.

Finally the limiting Gaussian mean of the displayed exponential is $\exp[-\sum_e|\theta_e|^2/2+\sum_{e,f}(\Pi_X)_{ef}\theta_e\cdot\theta_f/2]$. Simultaneous color conjugation and simultaneous sign reversal preserve it. The two semiconvex secants therefore give (1) at the true signed normalization. All link rotations here are on the indicated single electric slab and require no change of the thermal seam.
