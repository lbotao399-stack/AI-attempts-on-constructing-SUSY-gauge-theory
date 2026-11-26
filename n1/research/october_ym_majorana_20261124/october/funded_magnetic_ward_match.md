# Six October Wilson plaquette means and a magnetic Ward zero on the same lattice

Take the funded isotropic $SU(2)$ Wilson measure at fixed physical period, with side $N$, $V=N^4$ sites and coefficient $\beta$ multiplying the defect $1-\operatorname{tr}_{\mathbf2}(U_P)/2$. Write $E_P$ for the sum of the $V$ defects in orientation $P$. For the interacting integral use one adjoint thermal Wilson–Majorana field of bare mass $m$ and six stiffnesses $\beta\lambda_P$. The two-current magnetic subtraction uses the spatial divergences of the magnetic parts of the original point-split currents and the magnetic mass insertion, with the original $12$ gluino-glue spectator at separation $R e_3$ on the same time slice. In its two spin projections write $s+zt'=b h$, where $s,t'$ are the two current columns, $h$ the mass column, $z$ the mixing coefficient and $b$ the fitted mass. The common division of the two clovers by the reference $g=2/\sqrt{\beta}$ is the same on all columns. [Original sources and magnetic subtraction](../wilson/signed_window/magnetic_ward_tuning_root.md) · [Funded coupling](selected_lattice_curvature.md)

There is an integer sequence $L_N\to\infty$, $L_N\le\sqrt N$. For every $R=R_N\to\infty$ with $R\le L_N$, all sufficiently fine lattices admit positive multipliers and a real mass in $[-1/R,1/R]$ such that, in the same signed vacuum,

$$
\langle E_P\rangle_{m,\lambda}=\langle E_P\rangle_{\mathrm g,1}
\quad\text{for all six }P,\qquad b=0,\qquad
\max_{P}|\lambda_P-1|\longrightarrow0,\quad
Rm\longrightarrow0,\quad z\longrightarrow\tfrac12 .
$$

Here $\langle\cdot\rangle_{\mathrm g,1}$ denotes the exact pure Wilson expectation at this cutoff. A single common stiffness gives the same Ward zero and equality of the **averaged** plaquette at each cutoff. All quantities below refer to the original thermal normalization.

**Uniform comparison on a fixed mass interval.** Fix a compact interval about zero inside $(-1,\infty)$ within the range of the [canonical transfer estimate](../wilson/signed_window/fixed_negative_mass_pressure.md). On a compact positive stiffness rectangle the pressure difference between the signed and pure partitions, divided by $V$, differs from $N^{-3}\log\|F(I,m)\|$ by a quantity tending uniformly to zero. Here $F(I,m)$ is the spatial Fock density at flat links. The same comparison holds after multiplying both integrands by the exponential of any fixed real multiple of the sum of spacetime translates of one bounded spatial gauge test at a fixed patch, with its $\sqrt{\beta}$ arguments held fixed.

Indeed in the [one-link spectral order and spatial form proof](../wilson/signed_window/fixed_negative_mass_pressure_review.md), apply the electric estimate at $x=\beta\lambda_{0i}$ on each bond of direction $i$. Each $x$ is between two fixed positive multiples of $\beta$. In the pure lower integral restore each reduced temporal coefficient to its own $x$, using the positive coordinate integral and the nonnegative Wilson defects. The spatial coefficients and test commute with the tree color rotations. In the positive pure measure with the test, halving all stiffnesses while keeping the test fixed increases the log partition by at most the untilted halving cost plus twice the supremum of the extensive test. Jensen's inequality then gives a bound $C/\beta$ for every mean plaquette defect by translation invariance. The same bound holds in the positive pure measure tilted by the log Fock norm, whose absolute size per site is bounded on the mass interval. For spatial box side $l$, the spectral and spatial comparison costs per site are bounded by

$$
C\left(l^{-1}+l/\sqrt{\beta}+l^4/\beta+N^{-1}\right).
$$

The constant is uniform on the two compact parameter sets at each fixed test and tilt. Take $l=\lfloor\beta^{1/5}\rfloor$. Boundary deletions and the invariant maximizing vector are the same as in the isotropic calculation. In particular the flat Fock term cancels exactly between two gauge stiffnesses or two such tests at the same mass.

The six-pressure and six-gradient arguments in the [finite matching proof](funded_isotropic_tuning.md) now apply uniformly over this fixed mass interval. For the temporal derivatives the one-coordinate doubling comparison stays in an enlarged compact positive rectangle; its volume-normalized pressure ratio bounds the same electric moment as before. Thus every gauge zero in the chosen compact rectangle converges to the unit multipliers, uniformly in this mass interval, when its target is the six pure finite values. The positive-definite limiting Hessian, the lateral face signs and strict positivity of the finite thermal partition still give a compact gauge-matching path between any two prescribed mass caps in the interval.

**The magnetic columns on those exact gauges.** At each fixed separation $R$ take any sequence of such gauge zeros and masses tending to $m_*$. The multipliers tend to one. In the pure log partition with any fixed bounded translated spatial test, the derivative per site with respect to a multiplier is bounded by the preceding halving estimate. Changing the multipliers to one therefore changes that log partition per site by a quantity tending to zero. The same holds at zero tilt. With the signed-to-pure pressure comparison and the convex two-secants argument this gives the original isotropic rooted spatial Maxwell law at these multipliers. For a spatial plaquette with quaternion scalar $q_P$ and vector $v_P$, $\beta |v_P|^2/2\le\beta(1-q_P)$. The right hand side has mean tending to $3/4$, here also by exact pure matching. The limiting Maxwell vector has the same half squared mean. Thus the squared vector norms are uniformly integrable, including every fixed clover combination by Cauchy–Schwarz. For the single common dial the spatial mean has the same limit by the six-gradient convergence.

For the fermion factor the positive-slice excitation inequality uses the same difference of signed and maximal-Fock pressure, already controlled uniformly above. The occupation matrices and the finite mass bounds on coherent rows depend only on the spatial links and $m$. The [equal-time source proof](../wilson/signed_window/signed_slice_gluino_hierarchy.md) and its [fixed-mass extension](../wilson/signed_window/fixed_negative_mass_pressure.md) give the flat Wilson two-gluino row at $m_*$ against bounded one-slice gauge multiplications. Truncating the two clovers and using the preceding uniform integrability removes the bound on this test. Thus each original magnetic column at fixed $R$ converges to its isotropic infinite-lattice free value at the same mass, uniformly over the compact mass interval and the confined exact gauges. Uniformity follows by taking a convergent mass subsequence in any proposed counterexample and using continuity of the fixed-separation free Wilson entry.

**Choosing the separation and solving both conditions.** For each integer $j$ choose a cutoff beyond which every column error at $1\le R\le j$ is at most $j^{-10}$ on the confined exact gauges and the mass interval. Increase the thresholds to at least $j^2$. Their inverse, rounded down, gives $L_N$. The current and mass columns are multiplied by $R^8,R^8,R^7$, respectively, so these errors vanish uniformly. Put $\tau=Rm$. At rescaled separation $r=1$, the [free radial computation](../wilson/signed_window/magnetic_ward_tuning_root.md) gives the limiting two spin projections, after removal of the common color multiplicity:

$$
\frac{1}{\pi^2}
\begin{pmatrix}
\Delta''+2\Delta' & 2\Delta' & \tau\Delta\\
-\tau\Delta' & 0 & -\Delta'
\end{pmatrix},
\qquad
\Delta(r)=\int_0^\infty(4\pi t)^{-2}e^{-\tau^2t-r^2/(4t)}\,dt .
$$

Primes denote radial derivatives at $r=1$. The determinant of the last two columns is $-2(\Delta')^2/\pi^4$; it is bounded away from zero for $|\tau|\le1$ by the heat integral. The radial equation $\Delta''+3\Delta'=\tau^2\Delta$ gives $Rb-\tau\to0$ and $z\to1/2$ uniformly on the confined matches. In particular $b$ has opposite signs at the two mass caps $m=\pm1/R$. On the exact gauge-matching path between them the fitting determinant is nonzero and $b$ is continuous. The intermediate value theorem gives $b=0$ on that same path, whence $Rm\to0$. The argument holds separately for the single isotropic matching path. [Exact Clifford replay](../wilson/signed_window/verify_magnetic_ward_root.py)

The subtraction uses spatial magnetic contributions at physical separation equal to the torus period times $R/N$, which tends to zero. Electric and temporal contributions, fixed physical separation and next-step admission of the interacting source family remain open. [Independent review](october_magnetic_matching_review.md)
