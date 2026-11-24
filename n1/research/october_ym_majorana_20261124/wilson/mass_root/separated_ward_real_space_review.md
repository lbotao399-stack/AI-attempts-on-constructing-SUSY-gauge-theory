# Independent real-space and sign review of the separated Ward mass

Reviewed by OpenAI Codex for Li Botao, 24 November 2026. The [signed fixed-volume result](separated_point_split_ward_mass.md) passes for the stated $32^4$ lattice, $t=15$, unconditioned compact Wilson law and specified separated source. The [independent real-space check](verify_real_space_ward.py) uses integer site shifts in all four directions. At $3^4$ it solves the periodic scalar Poisson and antiperiodic Wilson normal equations in rational arithmetic, checks every unreduced site equation, constructs the four clover curls by explicit translations, and evaluates the two ends of both split links. All six entries agree with the separate Fourier program at $t=0,1,2$, including seam crossings. At $t=1$, bare mass zero, the rows $1,\gamma_0$ and columns $S,T,\chi$ are
$$
 \begin{pmatrix}
 -883586785/177461011728 & -303277391/59153670576 & 1943925/2190876688\\
 462701683/44365252932 & 0 & 883586785/88730505864
 \end{pmatrix}.
$$

**Conventions.** In [Farchioni et al., Eqs. (5), (16), (17), (20), (22), (29)–(33), (46)](https://arxiv.org/pdf/hep-lat/0111008), summing both orientations in the supercurrent and in $\chi$ cancels the fundamental color trace factor $1/2$. The reference spatial spectator instead sums only $i<j$, retaining its factor $1/2$. The note doubles that spectator uniformly. Its supercurrent has the minus sign of Eq. (16); its temporal mixing matrix is $\gamma_j$ for $p=(0,j)$. In the canonical Wilson variables the propagator contracted into $O^T C$ has spin numerator $m+W-i\gamma_\mu\sin k_\mu$ followed by $C^{-1}\Gamma_{p'}^TC=-\Gamma_{p'}$. In hopping variables the two field conversions cancel the inverse hopping prefactor, and the hopping partition conversion cancels between normalized numerator and denominator. The two clovers supply the common $g^2$ and the adjoint diagonal contributes three. The temporal sum uses $q_0=2\pi j/N$, $k_0=(2j+1)\pi/N$ separately; the spatial sum imposes $\boldsymbol k=-\boldsymbol q$. Tracing against $\gamma_0$ annihilates the mixing column: its scalar numerator has an electric and a magnetic two-plane, and its vector numerator an odd number of gamma matrices. Both independent determinant and trace factors survive the signed calculation as specified.

There is a closed sign and magnitude test at $N=32$ itself. In the harmonic $q=0$ term the limiting covariance on the color-plane coordinates is $I/3$. With $s=1+m$, the spatially constant free propagator $G(t)$ has eigenvalues $s^{N-1-t}/(1+s^N)$ and $-s^{t-1}/(1+s^N)$ on the $+1,-1$ eigenspaces of $\gamma_0$, for $1\le t<N$. Multiplying the finite signed shifts by their geometric inverse establishes these formulas. The three magnetic source planes cancel the curvature factor $1/3$. The harmonic unprojected correlators at $1<t<N-1$ consequently obey
$$
 \chi_{\rm harm}(t)=G(t)/N^4,\qquad T_{\rm harm}=0,\qquad
 S_{\rm harm}(t)=\tfrac12(s-s^{-1})\chi_{\rm harm}(t).
$$
The last identity follows by applying the original normalized backward point-split difference, $-\gamma_0[G(t+1)-G(t-1)]/(2N^4)$. At $m=0$, both the harmonic temporal projection of $\chi$ and the mass derivative of the temporal projection of $S$ equal exactly $1/(2N^4)$.

**Whole mass interval.** At bare zero the squared free singular gap satisfies
$$
 W^2+\sum_\mu\sin^2k_\mu
 =2\sum_\mu (1-\cos k_\mu)
 +2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)
 \ge 4\sin^2(\pi/64)>(9/100)^2 .
$$
This validates the resolvent radius independently of floating-point threshold comparisons. The certificate bounds both signs of each trigonometric product, uses outward interval division and addition, and rounds the Taylor truncations with their respective derivative bounds. The Fourier-coordinate factor $2^{-15}$ in the spatial sum at $N=32$ is exactly representable; the phase sums have two further factors $1/32$. Negative and positive representative modes are paired by cubic spatial invariance with the two stated spin projections. The paper's endpoint inequalities and its narrower bare-zero mass interval follow from the actual printed enclosures. The denominator $t'_1h_\gamma-t'_\gamma h_1$ remains separated from zero. Uniform $C^1$ convergence preserves the strictly increasing reduced numerator, and its two opposite endpoint signs produce the unique simple zero. Analyticity in finite $\beta$ follows from compact integration of the entire gauge weight times the polynomial Majorana minors, followed by implicit differentiation near the zero. This proves an estimator zero on one finite lattice; Farchioni's higher-dimensional defect and its control along a common continuum trajectory remain separate.
