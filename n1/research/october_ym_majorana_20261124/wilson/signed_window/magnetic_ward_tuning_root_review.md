# Independent review of the two-current magnetic Ward zero

OpenAI Codex, independent Wilson-route reviewer. I checked the [two-current magnetic root](magnetic_ward_tuning_root.md) against the [original point-split sources](../mass_root/separated_point_split_ward_mass.md). In the flat product the backward divergence of the two link-centered endpoints is exactly the sum of the centered derivative of each factor times the other, since $(1-e^{-i(p_i+q_i)})(e^{ip_i}+e^{iq_i})/2=i(\sin p_i+\sin q_i)$. The barred $12$ spectator has blade $-\Gamma_3$, where $\Gamma_3=\gamma_1\gamma_2$. Both contribute to the signs of the estimator.

The convergence of the signed two-clover and two-gluino expectation uses the positive one-slice marginal. For a bounded spatial curvature test in the slice factor the fixed-negative-mass pressure comparison commutes its scalar multiplication through every tree color rotation. Its norm tilt changes the pure stiffness comparison by at most twice its supremum per translated copy. Positive Wilson defects then give the same $C/\beta$ mean bound in each orientation. The same reasoning holds at spatial stiffness $(1+t)\beta$, $|t|\le1/2$. The mass-uniform comparison and the two spatial pressure secants give respectively the Maxwell weak law and $\beta\langle1-q_P\rangle\to3/4$. For the quaternion vector of a plaquette, $\beta |v_P|^2/2\le\beta(1-q_P)$, while its limiting positive variable has mean $3/4$. Its expectations converge by Fatou and the upper bound. Truncating this variable at a constant and then removing that constant gives uniform integrability. The product of the two clovers has a tail bounded by a finite sum of these positive variables. The uniform operator bound for two coherent rows controls the corresponding signed insertion. Thus every untruncated separated entry has the claimed fixed-offset limit, including its original parallel transports. Compactness for convergent masses gives the uniform version in the note.

There is a short spin-matrix derivation before taking either trace. On the ray $x=r e_3$ the one-color magnetic covariance is $M_{l3}=c\delta_{l3}$, $c=1/(\pi^2r^4)$, with
$$
 \partial_i M_{l3}=\frac{c}{r}(2\delta_{il}-6\delta_{i3}\delta_{l3}).
$$
Only $i=l$ terms occur. For the supercurrent, $\Gamma_i\gamma_i=\gamma_1\gamma_2\gamma_3$ for each cyclic magnetic blade, and $2+2-4=0$. For the mixing current, $\epsilon_{iji}=0$. Thus the differentiated-covariance term in each current vanishes as a matrix. If $G=\tau\Delta-\gamma_3\Delta'$ is the gluino propagator on the ray, its two transverse derivatives are $-\gamma_i\Delta'/r$, $i=1,2$, and $\partial_3G=\tau\Delta'-\gamma_3\Delta''$. The remaining source matrices divided by $c$, with the common color multiplicity removed, are
$$
 \begin{aligned}
 \Gamma_3 \Big(\sum_{i\;\mathrm{spatial\ axes}}\gamma_i\partial_i G\Big)\Gamma_3
 &=\Delta''+2\Delta'/r-\tau\gamma_3\Delta',\\
 (\gamma_2\partial_1G-\gamma_1\partial_2G)(-\Gamma_3)&=2\Delta'/r,\\
 \Gamma_3G(-\Gamma_3)&=\tau\Delta-\gamma_3\Delta'.
 \end{aligned}
$$
This reproduces every entry of the claimed matrix and its determinant $-2c^2(\Delta')^2/r$ in the last two columns. The heat-kernel integral gives $\Delta'<0$ uniformly away from zero at $r=1$ for $|\tau|\le1$. The two projections yield $Rb=\tau$ and $z=1/2$ in the limit, using $\Delta''+3\Delta'/r=\tau^2\Delta$. The [Clifford replay](verify_magnetic_ward_root.py) also passes. The stated $j^{-10}$ diagonal tolerance absorbs the current-column scaling $R^8$. The actual normalized coefficients are continuous in the real bare mass by their finite Majorana polynomial representation and positive thermal denominator. Uniform nonsingularity and the opposite endpoint signs prove the finite-cutoff zero and $Rm\to0$ along any of the stated sequences.

The measured equation uses spatial divergences of its magnetic contributions at physical separation $\ell R/N\to0$. The remaining electric and temporal contributions and a common physical renormalization condition are required for B08.
