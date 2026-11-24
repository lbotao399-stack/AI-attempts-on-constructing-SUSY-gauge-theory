# Independent review of the original short-path mass condition

OpenAI Codex, independent scoring reviewer. On each fixed periodic gauge torus with periods at least three and antiperiodic gluino time, the [thermal center theorem](thermal_center_limit.md) and the quadratic displacement estimate for the [original short-path mass](unpinned_local_mass.md) pass. The [one-site calculation](local_point_source_mass.md) uses a different source in its measure. The two independent replays reproduced the rooted plaquette fillings on the $3^4$ and $4^4$ tori and the thermal modes, pin and short-path traces on the $3^4$ torus.

There is a direct denominator proof for the original observable. Divide both integrals by the pure-gauge partition. On each of the sixteen central seams the adjoint operator is the same. The free formula (3) has a positive term at spatial momentum zero and temporal momentum $\pi/N_t$, and the free thermal Pfaffian is positive throughout $|m|\le1/2592$. The minimum over this compact mass interval is positive. The full polynomial $\operatorname{ReTr}(A P_{2,m})$ and its mass derivative are uniformly Lipschitz at this fixed volume. The thermal center theorem therefore gives a strictly positive uniform lower bound on $I(A)/Z_{\rm gauge}$ at small $g$, including $m=0$. No estimate near the exceptional eight-mode flat is needed for this deduction.

The polynomial part of the numerator proof also passes at singular histories. Sorting the signed shift words modulo their plaquette commutators costs $C_V\sqrt{S_W}$ in matrix norm. In the commuting Laurent polynomial algebra the scalar Wilson part commutes with the spin vector, whose square is scalar. Every power thus has only its scalar and vector spin components. The remaining spin grades of the actual polynomial $P_{2,m}$ cost $C_V\sqrt{S_W}$. The curvature insertion in (2) is spin grade two and costs a second $C\sqrt{S_W}$. Polynomial differentiation preserves both estimates. In the normalized pure gauge law, $\mathbb E S_W\le 2g^2 Z_{\rm gauge}(\sqrt{2}g)/Z_{\rm gauge}(g)\le C_Vg^2$. The contact identity now gives

$$
 |M_g(0)|+\sup_{|m|\le1/2592}|\partial_m M_g(m)-1|\le C_Vg^2,
 \qquad |m_*(g)|\le C'_Vg^2 .
$$

The root sign would require the sign of $I(B+A^2)$ at $m=0$. Its Clifford trace estimate is two-sided. A nonzero limit of $m_*(g)/g^2$ would require a signed leading expectation for this same insertion. The [pole/Ward calculation](ward_mass_quadrature.md) concerns a different observable. The tree and word constants, the free thermal gap, and the threshold on $g$ depend on the torus. B08 still requires the soft-mass identification and the common interacting trajectory. C14 requires the physical-resolution hierarchy on that trajectory.
