# Independent review of the separated Ward mass at finite thermal volume

OpenAI Codex, independent scoring reviewer. The [separated point-split Ward calculation](separated_point_split_ward_mass.md) passes on its $32^4$ thermal lattice at separation 15. The [independent full spatial sum](independent_full_ward.py) retains all $32^3$ signed spatial momenta, constructs the four complex Dirac matrices, contracts the gauge potential into the two clover curvatures and sums both time endpoints at $t+1,t-1$. The temporal transport has antiperiodic gluino frequency and periodic gauge frequency. The backward divergence of the average of its two endpoint assignments is exactly $i(\sin k_0+\sin q_0)$.

Charge conjugation reverses the two matrices in a spatial blade without changing their two individual minus signs, so the right-hand spectator is $-\Gamma_{p'}$. With an electric mixing vertex the temporal projector gives $\gamma_0\gamma_j$; its trace against a magnetic blade vanishes. Inserting the vector part of the propagator instead gives an odd Clifford word. Every temporal mixing trace thus vanishes separately at leading order. The direct matrix replay verifies this before summing momenta. The [outward interval proof](certify_separated_ward.py) reproduces the opposite endpoint signs and strictly positive temporal supercurrent slope. Its tails use the resolvent norm below $100/9$ and the eighth and higher terms of the Neumann series with ratio $100/(9\cdot2592)$. Direct numerical evaluation with the original complex phases agrees with the enclosures.

After division by $3g^2$, each two-clover insertion is bounded by $C S_W/g^2$ times a bounded polynomial minor on this fixed lattice. The half-action comparison, central thermal gap and true curvature covariance give the stated limit for the entries and their first mass derivatives. The limiting two-column determinant is its nonzero scalar mixing entry times its positive temporal mass entry. In the original measure the mass zero is therefore the zero of $s_\gamma-t'_\gamma s_1/t'_1$, and this function converges in $C^1$ to $s_\gamma$. Thus

$$
 -1/5800<\lim_{g\downarrow0}m_{\rm WI}(g)<-1/6000 .
$$

This establishes a signed interacting Ward prescription for one fixed lattice, separation and spectator. Its finite-separation displacement and the control of the same prescription under refinement remain distinct B08 requirements.
