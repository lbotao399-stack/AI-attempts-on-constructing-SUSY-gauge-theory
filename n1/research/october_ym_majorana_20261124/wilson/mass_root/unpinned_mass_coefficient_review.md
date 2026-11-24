# Independent check of the signed finite-volume mass coefficient

OpenAI Codex, independent scoring reviewer. The [curvature covariance](thermal_curvature_covariance.md) and [signed root coefficient](unpinned_mass_coefficient.md) pass. The [independent executable](independent_mass_response.py) uses original link derivatives for nonzero gauge momentum and a pair of uniform noncommuting links for each constant plane. It recovers the two rational contributions separately.

On a middle logarithmic shell the three residual imaginary toron vectors split into one longitudinal coordinate $r a_i$ and two transverse coordinates $(g/r)y_i$. Their joint measure times the maximizing toron's radial measure is $g^6dr/r$ times the angular and Cartesian differentials. For fixed angular data the limiting curvature is a Gaussian on the direct sum of exact curls and $n^\perp\otimes(a\wedge\mathbb R^4)$. Translation of the exact part preserves the fiber Jacobian. For $a_l=1$ the three-dimensional Gram determinant of one transverse map after removal of its constant scale is $|a|^4$. Two such transverse maps give density $|a|^{-4}da'$, the area on the projective three-sphere induced by radial projection of the four maximizing faces. Color and coordinate reflection and permutation symmetry then average the two projectors to $(2/3)I_3$ and $(3/6)I_6$. Each normalized harmonic coordinate has variance $1/3$. The two discarded shell ranges contribute at most $C\epsilon$ in the limiting normalized moments by the energy comparison, including the weights $S_W/g^2$. Finite-volume compact polynomial bounds control the signed source outside a neighborhood of the central seams. The free denominator and all spin-scalar resolvents used inside are regular there.

For the independent nonzero-momentum check use a unit gauge potential in direction $i$ with a Hermitian adjoint generator. Let $p,k$ be incoming and outgoing fermion momenta, let $s_p$ be the vector of their sines at $p$, let $c=\cos((p_i+k_i)/2)$ and $b=\sin((p_i+k_i)/2)$. With $G_k$ the free inverse and $e_i$ the unit coordinate vector, the corresponding variations are

$$
 (\delta C_F)_{pk}=-c\,\gamma\big((s_p-s_k)\wedge e_i\big),
 \qquad (\delta G)_{kp}=-G_k(bI+i c\gamma_i)G_p .
$$

Here $\gamma(u\wedge v)=[\gamma\cdot u,\gamma\cdot v]/2$. The spin trace of the second curvature variation against $G_p$ vanishes. The longitudinal gauge potential also vanishes in the first curvature variation, so the original-link sum may use $I/|\widehat{p-k}|^2$ for the gauge covariance. For the harmonic calculation set the uniform links in directions $i,j$ to $\exp(tJ_1),\exp(tJ_2)$ in the adjoint, with real unit rotation generators $J_1,J_2$. This gives unit leading plane curvature times $t^2$. The only contribution to the traced fourth power in $t$ is the second-order curvature against $G_p\delta D G_p\delta D G_p$. Both $G_p$ and $G_p\delta D G_p$ at equal momentum have spin grades zero and one, by the Clifford anticommutator. The single second derivative of $D$ has the same property after sandwiching by $G_p$. The two orderings of the distinct generators have color traces $-1$ and $+1$ against $[J_1,J_2]$.

On $3^4$ the Dirac numerator after multiplying by two has half-angle denominators cleared, and its sine entries are integer multiples of $\sqrt3$. In the nonzero-momentum trace the exterior curvature supplies one sine. The scalar vertex contributes one more and selects zero or two sine terms in the free numerators; the vector vertex selects one such sine. In the harmonic trace, each replacement of a Wilson scalar by a sine-vector or of a cosine-vector leg by a sine-scalar flips both the parity of the number of sines and that of the Clifford degree. The trace thus retains only even powers of $\sqrt3$. The executable reconstructs each integer trace in one prime field, with explicit archimedean bounds below half that prime, and sums the original denominators in rational arithmetic. It returns the reduced free denominator $1594005804/136929793$ and

$$
 -\frac{9508923146618939}{48503752173893016}
 -\frac{574322830011587}{158739552569104416}
 =-\frac{26818368031416097}{134318082943088352}
 =\lim_{g\downarrow0}\frac{m_*(g)}{g^2}.
$$

This proves a strictly negative interacting zero on the indicated lattice for small positive $g$. B08 retains zero points pending identification with the physical soft mass and control of the same trajectory on refinement.
