# Independent review of the sector comparison for the funded Ward zeros

OpenAI Codex, independent review for Li Botao. The calculation below uses the original periodic-spatial, antiperiodic-temporal Wilson–Majorana operators on the [funded fixed-period meshes](funded_ward_times.md). The source under audit is the comparison of the three undivided Ward polynomials with their tiled counterparts in the running mass disk.

**The trace along a complex ray.** For $D_U$ the zero-mass Wilson operator, write $G_z=(D_U+z)^{-1}$. On the cap $E\le JV/\beta$ for the total plaquette price $E$, use the gauge frame separately rooted at each diagonal site $x$. At displacement $y$ from $x$, the mean over roots of the squared changed hopping block is at most $C_J(1+d(y,0))^2/\beta$ in the Hilbert–Schmidt norm, where $d$ is periodic graph distance. Within the centered coordinate box the comparison path uses at most $C(1+d(y,0))$ faces. At a coordinate cut $d(y,0)\ge N/2-1$ covers the bounded cost. Both operators have the same temporal spin sign. The same estimate holds for reversed hops, including their thermal seam signs. [Rooted frame and Fourier difference estimates](../signed_window/critical_mass_anchored_normalization.md)

Take $|\arg z|\le\theta<\pi/2$ and $\eta=\pi/2-\theta$. The two free eigenvalues at momentum $p$ have the form $W(p)\pm i|\sin p|$, where $W(p)$ is the Wilson scalar symbol. For either eigenvalue $\lambda$ the angle between $z$ and $\lambda$ is at most $\pi/2+\theta$, giving
$$
 |z+\lambda|\ge \sin(\eta/2)(|z|+|\lambda|),\qquad |\lambda|\ge c\,d(p,0)
$$
with momentum torus distance in the second inequality. At the origin the linear sine term gives this bound, and the Wilson scalar term lifts the other corners. The free symbol is normal. Its difference quotient in a momentum coordinate is thus bounded by $C\eta^{-2}(|z|+d(p,0))^{-2}$ for $0<\eta\le1$ and $|z|\ge N^{-1}$, since the adjacent denominators are comparable up to an absolute factor. Translation by $2\pi/N$ permutes the thermal grid also in time. Parseval and four-dimensional shells bound the displacement-weighted free squared norm per root by $C\eta^{-4}(1+|\log|z||)$ when $N^{-1}\le|z|\le1$. For $|z|\ge1$ the corresponding bound is $C\eta^{-4}/|z|^2$, using the unweighted $1/|z|$ and the difference-quotient $1/|z|^2$ bounds.

Write $F_z$ for the flat inverse and $\Delta$ for the difference of the two zero-mass Wilson operators in the frame rooted at $x$. The two resolvent identities, used in opposite orders, give
$$
 G_z-F_z=-F_z\Delta F_z+F_z\Delta G_z\Delta F_z.
$$
Evaluate the trace at the root before summing over $x$. In each linear term the free factors are color scalar, and the hop is a spin projector times the changed adjoint color transport. For every such real orthogonal transport $R$, including inverse hops,
$$
 \operatorname{tr}(R-I)=-\tfrac12\|R-I\|_{\rm HS}^2.
$$
The common seam sign is a scalar in spin-color space. Average the squared chord over roots at each displacement and use Cauchy–Schwarz on the two neighboring weighted flat kernels. This bounds the linear trace per site by $C_J\beta^{-1}\eta^{-4}(1+|\log|z||)$ for $N^{-1}\le|z|\le1$.

For $E_x$ the site evaluation, the absolute root trace of the quadratic term is at most
$$
 \|E_x F_z\Delta\|_{\rm HS}\,\|G_z\|_{\rm op}\,
 \|\Delta F_z E_x^\dagger\|_{\rm HS}.
$$
At each endpoint of either exterior factor only finitely many neighboring hops contribute. Its squared Hilbert–Schmidt norm is bounded by the sum of the squared contributions times the fixed hop multiplicity. On averaging over $x$, each of these squares contributes the mean squared chord times the squared flat kernel at its displacement. Each mean squared endpoint norm therefore has the previous bound $C_J\beta^{-1}\eta^{-4}(1+|\log|z||)$. Applying Cauchy–Schwarz in $x$ to their product uses both separate estimates. The middle inverse in its own root frame has operator norm at most $1/(\operatorname{Re}z)\le C/(\eta|z|)$ by accretivity. For $N^{-1}\le s=|z|\le1$ this yields
$$
 V^{-1}|\operatorname{Tr}(G_z-F_z)|
 \le C_J\beta^{-1}\eta^{-5}(1+s^{-1})(1+|\log s|).
$$
For $s\ge1$ in the sector, the linear and quadratic terms decay as $s^{-2}$ and $s^{-3}$ respectively with the same prefactor. In the exterior $|z+4|>20$, Neumann bounds on both inverses give these same powers of $|z+4|$ with an absolute angular constant. The one-half real trace integral gives the log Pfaffian ratio because the two monic Pfaffians have ratio one at infinity and neither has a zero on the corresponding ray. Integrate along rays centered at zero in the sector, and centered at $-4$ in the exterior. On the sector down to $s\ge r/4$ the result is bounded in modulus by $C_JV\beta^{-1}\eta^{-5}(1+|\log r|)^2$.

**Sector propagation.** For $L=1+\log\beta$ take $\eta=1/L$, $\theta=\pi/2-\eta$, $\alpha=\pi/(2\theta)$ and
$$
 r=\beta^{-1/3}L^2,\qquad \delta=\beta^{-2/3}L^5.
$$
The mass-compensated rational function has log upper $U=C(V\beta^{-1}L^7+N)$ on the exterior and the sector translated to vertex $r/4$. The spatial sums and coefficients left after compensation cost at most $CN$, uniformly on the time band. The fixed positive disk reached from infinity can be chosen in a compact subset of all these sectors. With $f(z)=(z-r/4)^\alpha$ on the sector and $s=(7r/4)^\alpha$, the positive Green function is $\log|(f(z)+s)/(f(z)-s)|$. It vanishes on both rays and at infinity. On $|z-2r|=r/4$ its upper is independent of $N$ by scaling $z$ by $r$ and compactness for $1\le\alpha\le3/2$. This circle is inside the sector eventually. On the fixed positive disk its lower is $c r^\alpha$ by $|f+s|^2-|f-s|^2=4s\operatorname{Re} f$. Subharmonic comparison thus costs $CU/r^\alpha$. Since $(\alpha-1)\log(1/r)$ stays bounded,
$$
 U/r^\alpha\le C V\delta,\qquad r^2L=\delta.
$$

**Pressure and zeros.** Normalize at $v=1/\beta$ with the actual positive $Z_v$, and remove the linear free tangent $kAVz$ in the logarithm for vacuum power $k$. The positive ray with a fixed interior angle and $v\ge N^{-1}$ gives $Z_v/Z_{\rm g}\le Q_N(v)e^{CV\beta^{-1}L^2}$; here $Q_N$ is the monic free Pfaffian. The failed action cap costs $e^{-JV/4+CV}$, which is absorbed using a large fixed $J$ and the free thermal lower $Q_N(v)\ge e^{-CV}$. The flat linear Taylor error at the anchor is $C(Vr^2+Vr/N)$ and $\log[Q_N(v)/Q_N(0)]\le CVv$. The [deterministic local trace and the pressure-subtracted disk estimate](../signed_window/critical_mass_true_ward_anchor_pressure.md) cost $CV[v+(r+v)\beta^{-1/2}L+(r^2+v^2)L]$ relative to $Z_v$ plus the logarithm of the coordinate prefactor. All these errors are bounded by $CV\delta$. In particular replacing the reference by the old cost $CV\beta^{-1/4}$ would not suffice at this exponent.

The normalized analytic function therefore has at most $CV\delta$ zeros in $|z|\le16r$ by Jensen at its possibly complex anchor. Division by disk Blaschke factors for a regular disk centered at zero preserves the conjugate pairing, and Harnack bounds the residual factor on $|z|\le8r$. Its entire pressure multiplier is common to the full and cut functions and positive on the real axis. Their normalized difference is at most $e^{-VA_N/3}$ since multiplication costs at most $e^{CVr}$ and $Z_v/Z_{\rm g}\ge1$. The monic projected-root bound gives sets of physical diameter $C r e^{-cA_N/\delta}$ and the same total projected real length per observable and time. The zero-count conclusion includes multiplicities and the zero-free case. For the $O(N)$ times, summability on the scaled pole mass interval holds if $\beta\delta=o(A_N)$ at fixed period, because $\log N$ has order $\beta$ and the sides grow at least geometrically. This verifies the comparison at the endpoint. It supplies neither a sign of the interacting numerator at a prescribed mass nor a crossing through zero with nonzero fitting determinant.
