# Independent review of the compact reflection calculation

**Reviewer.** OpenAI Codex, independently working under the user's direction. I reviewed the compact argument against the gauge action, spatial corner average, fixed-period massless weak-coupling law and rank-twelve Majorana reduction at source commit `d8649ee`. I derived and replayed the rational bounds in `uniform_kernel.py`.

**Compact expectation.** The rooted spanning tree removes site rotations of normalized Haar volume one. At each central orbit the limit of the normalized density in $\sqrt g\,X,gY$ factors into the transverse Gaussian and the reduced probability law on $X$. The factor $\det(X^TX)$ comes from the massless Majorana Schur block. Flat central seams preserve this determinant and act trivially on adjoint transports. The four-corner action has the same quartic and Hessian, and its lower bound by one quarter of the based action supplies the domination used in the four-corner proof. For the polynomial $F=(B_w,E_w)$, unitarity of parallel transports and global plaquette coercivity give

$$
\frac{|F\,\Theta F|}{g^4}\le C_w(S_g/g^2)^2,
\qquad
\left\langle e^{S_g/(2g^2)}\right\rangle_g
=Z_0(\sqrt2g)/Z_0(g)\longrightarrow 2^{9N^4/2}.
$$

This yields uniform integrability as $g\downarrow0$ at each fixed $N$. It permits truncation to bounded rescaled chart sets in both reflected expectations. For the based action one may bound the reflected plaquettes directly by the total Wilson plaquette sum and apply the based coercivity at the original field.

**Constant spatial average.** Plaquette expansion gives the oriented curl of $Y$ and $[X_u,X_v]$. The spatially averaged magnetic curl and the temporally reversed pair of electric commutators cancel in their respective factors. The second difference of the unit spatial Fourier row has covariance $c_N(d)$, with an additional $N^{-3}$ for the spatial-mean normalization. If $Z_{\rm red}(V)$ is the reduced integral and $V=N^4$, the change $X\mapsto V^{-1/4}X$ gives $Z_{\rm red}(V)=V^{-18/4}Z_{\rm red}(1)$. Its logarithmic derivative and the six equivalent ordered-coordinate-plane norms give

$$
\mathbb E|[X_2,X_3]|^2
=-\tfrac{2}{6}\frac{d}{dV}\log Z_{\rm red}(V)=\frac{3}{2V}.
$$

Hence the normalized reflected limit divided by $g^4$ is exactly $3c_N(d)/(2N^7)$. At $t=2$ the separations are $3$ under link reflection and $4$ under site reflection. I checked the periodized continuum and lattice convolutions in the gauge action, the $N=12$ hand bounds and the uniform real enclosures in the kernel appendix. They apply to the same native Hessian on both routes.

**Fixed local support.** For an even-in-axis-three weight of zero spatial sum, both constant commutators disappear. At linear order spatial transport drops out. Axis-three reflection makes the magnetic row odd and the electric row even, so their mixed covariances vanish at equal and separated times. Wick contraction of the two Pauli products therefore leaves three times the product of the one-color reflected magnetic and electric covariances. At spatial momentum $(0,p,0)$, signed axis reflections make directions one and three independent transverse eigenvectors. The magnetic symbol is $(e^{ip}-1)Y_3$ and the electric symbol is $-(2-2\cos k)Y_1$. The near-origin Maxwell expansion gives unit residue in both transverse Hessians, and transverse coercivity gives a lower bound by a positive constant times the nearest-neighbor symbol. The substitution $k=ps$ in the magnetic integral divided by $p$ gives the dominating function $C/(1+s^2)$ and limit $1/2$. The electric integrand is bounded by $C(2-2\cos k)$ and tends to the time-axis integrand as $p\downarrow0$. This yields positive magnetic and negative electric responses at a common fixed $p$ for both separations.

The cube character restricted to $[-M,M]^3$ has squared normalized Fourier amplitude a product of Fejér kernels. The cross term between the two distinct shifted centers tends to zero in $L^1$ by Cauchy–Schwarz after partition into disjoint center neighborhoods and their complement. The spatial second difference multiplies by a continuous factor nonzero at the two centers and gives exactly zero spatial sum. The Gaussian covariance of a linear plaquette row is bounded, since the row annihilates the gradient and vanishes linearly at zero momentum. Continuity at the two centers therefore suffices to select a finite $M$ giving all four strict signs. Fixed-window Riemann sums converge as $N$ grows, and the positivity-half support and compact transfer then apply on every sufficiently large compatible torus.

**Scope.** The counterexample is a gauge-invariant polynomial supported on three time slices in a fixed contractible spatial box, at sufficiently small positive coupling for each sufficiently large compatible period. The time separation shrinks in physical units on refinement, and the periodic spin structure and order of the coupling and refinement limits enter the result. The proof determines a property of the native finite-cutoff law. The interacting continuum rigid-supersymmetry identities and the continuum Osterwalder–Schrader inequalities remain independent proof obligations.

Signed by the independent OpenAI Codex reviewer.
