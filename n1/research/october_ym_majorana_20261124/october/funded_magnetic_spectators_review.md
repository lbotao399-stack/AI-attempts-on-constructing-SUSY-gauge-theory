# Independent review of the three magnetic spectator blades

Separate OpenAI Codex AI review. The two rows project with $I,\gamma_3$ by spin trace divided by four. The columns are the spatial backward divergences of the magnetic parts of $S,T$, and the magnetic mass insertion $\chi$. In the separated continuum variables these columns carry the factors $R^8,R^8,R^7$. As in the source, divide out the three adjoint colors. The fitted equation is $S+zT=(Rb)\chi$. [Source conventions and original longitudinal calculation](../wilson/signed_window/magnetic_ward_tuning_root.md)

For the cyclic blade $\Gamma_n$ with label $n=1,2,3$ denoting respectively $23,31,12$, the barred spectator contributes $-\Gamma_n$. At $x=r e_3$ the covariance per color is $M_{ln}=c(2u_lu_n-\delta_{ln})$ with $c=1/(\pi^2r^4)$ and unit radial vector $u=e_3$. The free gluino factor is $G=\tau\Delta I-\gamma_3\Delta'$, with the source's radial massive Green function $\Delta$. At the ray,

$$
\partial_iG=\tau\delta_{i3}\Delta'I
-(\gamma_i-\delta_{i3}\gamma_3)\Delta'/r-\delta_{i3}\gamma_3\Delta'' .
$$

For spectator $23$, $M_{11}=-c$ and the only nonzero derivatives of its column are $\partial_1M_{31}=2c/r$ and $\partial_3M_{11}=4c/r$. For spectator $12$, $M_{33}=c$ and the nonzero derivatives are $\partial_1M_{13}=\partial_2M_{23}=2c/r$, $\partial_3M_{33}=-4c/r$. In each divergence use the source matrices $-\Gamma_l\gamma_i$ and $\epsilon_{ijl}\gamma_j$ on the left, and $-\Gamma_n$ on the right. For the transverse spectator $23$ the two product-rule contributions to the $S,T$ submatrix, divided by $c$, are

$$
\begin{pmatrix}2\Delta'/r&2\Delta'/r\\2\tau\Delta/r&2\tau\Delta/r\end{pmatrix}
+
\begin{pmatrix}-\Delta''-2\Delta'/r&-\Delta''-\Delta'/r\\
                 -\tau\Delta'&-\tau\Delta'\end{pmatrix}.
$$

Here the first matrix differentiates $M$ and the second differentiates $G$. For $12$ the first matrix vanishes. These traces also follow by inserting $\Gamma_l=\gamma_1\gamma_2\gamma_3\gamma_l$ and using $\operatorname{tr}(\gamma_i\gamma_j)/4=\delta_{ij}$. Rotating the first two axes exchanges the two transverse blades with the same projected columns. The three resulting matrices, including $\chi$, are

$$
\begin{aligned}
23,\ 31:\quad&
c\begin{pmatrix}
-\Delta'' & \Delta'/r-\Delta'' &-\tau\Delta\\
\tau(2\Delta/r-\Delta') &\tau(2\Delta/r-\Delta')&-\Delta'
\end{pmatrix},\\
12:\quad&
c\begin{pmatrix}
\Delta''+2\Delta'/r&2\Delta'/r&\tau\Delta\\
-\tau\Delta'&0&-\Delta'
\end{pmatrix}.
\end{aligned}
$$

At $\tau=0$, $\Delta=1/(4\pi^2r^2)$ and $\Delta''=-3\Delta'/r$. The scalar $S,T$ pair in units $c\Delta'/r$ is $(3,4)$ for each transverse blade and $(-1,2)$ for the longitudinal blade. The longitudinal pair forces $z=1/2$ and leaves $5c\Delta'/r=-5/(2\pi^4r^8)$ on each transverse blade. The full spectator leaves twice this residual.

For the full sum use $\Delta''=\tau^2\Delta-3\Delta'/r$. Its matrix in units $c$ is

$$
\begin{pmatrix}
5\Delta'/r-\tau^2\Delta & 2(5\Delta'/r-\tau^2\Delta) &-\tau\Delta\\
\tau(4\Delta/r-3\Delta')&\tau(4\Delta/r-2\Delta')&-3\Delta'
\end{pmatrix}.
$$

Its $T,\chi$ determinant in units $c^2$ is $-2[15(\Delta')^2/r-2\tau^2\Delta\Delta'-2\tau^2\Delta^2/r]$. In the source's heat kernel, changing variables to $y=r^2/(4t)$ gives

$$
\Delta(r)=\frac{1}{4\pi^2r^2}\int_0^\infty
e^{-y-\tau^2r^2/(4y)}\,dy,\qquad -r\Delta'\ge2\Delta>0 .
$$

The bracket in the determinant is strictly positive. Solving the two rows gives

$$
Rb=\frac{2\tau(\Delta/r-\Delta')(\tau^2\Delta-5\Delta'/r)}
{15(\Delta')^2/r-2\tau^2\Delta\Delta'-2\tau^2\Delta^2/r}.
$$

It has the sign of $\tau$. Since $\Delta'(r)=-2\Delta(r)/r$ at zero mass, the limiting full fit has $(Rb)'(0)=1$, $Rb(0)=0$ and $z(0)=-1/2$. For either transverse fit the zero-mass scalar equation gives $z(0)=-3/4$. The second row then gives $(Rb)'(0)=(1/4)(2\Delta/r-\Delta')/(-\Delta')=1/2$. These are slopes of the continuum fits.

**Common subtraction.** The longitudinal matrix forces $Rb=\tau,\ z=1/2$ at every real $\tau$. Substitution into the transverse scalar row gives exactly

$$
\frac{S+\tfrac12T-\tau\chi}{c}
=5\Delta'/r-\tau^2\Delta/2<0 .
$$

Thus at every scaled mass a single pair $(z,Rb)$ cannot solve the longitudinal and full spectator equations together. The full spectator's separate mass fit and the longitudinal spectator's separate mass fit both vanish at $\tau=0$, with distinct mixing coefficients.

**Signed-lattice scope.** Include the three fixed spectator blades in the finite family of current entries for the exact plaquette-matching diagonal. At fixed $j$ take cutoff thresholds so every unscaled error at radii through $j$ is at most $j^{-10}$ on the confined gauge-zero sets. The same original spin seams, Pfaffian, and split endpoints enter. For $R\to\infty$ up to the resulting $L_N\le\sqrt N$, the scaled errors tend to zero uniformly for $|mR|\le1$. The longitudinal and full determinants are bounded away from zero at $r=1$ on this compact scaled mass interval. The full fit has opposite mass signs at the two endpoints, so a separate full-spectator magnetic zero exists on each cap-spanning gauge-matching path, with $Rm\to0$ and $z\to-1/2$. The longitudinal zeros have $Rm\to0$ and $z\to1/2$. By compactness the strictly negative transverse residual after the longitudinal fit is bounded away from zero on this interval, excluding any common fitted pair for all sufficiently large such cutoffs. Coincidence of two finite bare mass zeros obtained using different fits is undecided. These statements concern the restricted magnetic equations in the window $|mR|\le1$ at physical separation tending to zero. [Mass-uniform diagonal on the exact gauge matches](october_magnetic_matching_review.md)
