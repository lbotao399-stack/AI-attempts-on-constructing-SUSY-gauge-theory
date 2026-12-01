# A separated supersymmetry Ward-mass zero in the signed Wilson measure

On the cubic thermal $32^4$ Wilson lattice use the spatial clover gluino-glue spectator at time zero and the two point-split current projections at time $t=15$. For all sufficiently small $g>0$ this gauge-invariant Ward mass has one simple bare zero $m_{\rm WI}(g)$ on $|m|\le1/2592$. It is real analytic in $\beta=4/g^2$, and

$$
 -\frac1{5800}<\lim_{g\downarrow0}m_{\rm WI}(g)<-\frac1{6000}.       \tag{1}
$$
The nonzero limit measures the finite-separation cutoff displacement of these current projections. The physical soft-mass trajectory requires a common refining family with its higher-dimensional Ward defect controlled.

## Original currents and signed mass condition

Use the [Wilson clover, Majorana field, thermal shifts and gauge action](../../../stage30_20261124/wilson/ward/current_and_ward.md). Write $F^a_p$ for the color component of the based clover in the ordered plane $p=(i,j)$, $i<j$, and $\Gamma_p=\gamma_i\gamma_j$. The mass operator is $\chi(x)=\sum_{p,a}\Gamma_p F^a_p(x)\lambda^a(x)$ and the spectator $O$ takes the same sum restricted to $1\le i<j\le3$. This spectator equals twice the conventional spatial trace insertion after using fundamental trace $1/2$. A common multiple of every correlator cancels. Both curvatures here are the dimensionless clovers before division by $g$. In the component convention of the usual Ward projection the matrices for the supercurrent and the mixing current are

$$
 L_{S,\mu}(p)=-\Gamma_p\gamma_\mu,\qquad
 L_{T,\mu}(i,j)=\delta_{\mu i}\gamma_j-\delta_{\mu j}\gamma_i .
$$
The minus sign is the supercurrent convention giving the positive mass term in the reference Ward equation. The local stage-30 current used the opposite sign with the corresponding minus mass in its divergence. Both point-split currents here multiply their matrix $L(p)$ by the complete link-centered bilinear

$$
 \tfrac12\sum_a [F_p^a(x)(T_\mu\lambda)^a(x)
             +(T_\mu F_p)^a(x)\lambda^a(x)].                     \tag{2}
$$
Here the gluino has its temporal seam sign and the transported curvature is periodic. The second term in (2) uses invariance of the color inner product to bring both endpoints to $x$. Take the backward divergence of (2). The sum over all spatial sink sites eliminates the three spatial divergences exactly. The remaining signed correlator matrices are those of $S=\nabla_0^b S_0$, $T=\nabla_0^b T_0$ and $\chi$, paired in that order with $\bar O(0)=O(0)^TC$ and summed over spatial sites at time 15. The Majorana contraction uses $D_W^{-1}C^{-1}$ wherever the background matrix is invertible. Its polynomial Berezin minor defines all configurations. The support of $O$ lies entirely at time zero, including its spatial clovers, so the Ward variation of this insertion at the sink time is zero. All clover corners, split endpoints and seam signs are kept. [Farchioni et al., (13), (16)–(17), (20), (22), (26)–(33), (46)](https://arxiv.org/pdf/hep-lat/0111008)

For each of $S,T,\chi$ project onto $1$ and $\gamma_0$ by the corresponding spin trace divided by four. Divide all entries by the same factor $3g^2$ (the three adjoint colors times the two clover scales), and retain the original signed vacuum normalization. Write the resulting real two-vectors as $s,t',h$. Real parts equivalently give the stated projections. The observed Ward mass $b$ and mixing ratio $z$ are defined by the two equations

$$
                  s+zt'=b h.                                      \tag{3}
$$
This is the standard finite-separation Ward estimator. The original change-of-variables identity retains its Wilson and discretization defects. At finite spacing (3) defines the two measured coefficients and does not discard those defects from the identity. No perturbative subtraction is imposed on (3).

## The weak-coupling matrix

Let $N=32$, $t=15$, and let $q$ run over periodic gauge momenta, $k$ over antiperiodic-time fermion momenta. Summing spatial sites sets $k_j=-q_j$ for all three spatial directions. The free propagator is

$$
 G(k,m)=\frac{m+W(k)-i\sum_{j=0}^3\gamma_j\sin k_j}{(m+W(k))^2+\sum_{j=0}^3\sin^2 k_j},\qquad W(k)=\sum_{j=0}^3(1-\cos k_j).
$$
In plaquette-center Fourier variables the actual clover has multiplier $v_{ij}(q)=\cos(q_i/2)\cos(q_j/2)$ from its four corners. Use the [true curvature covariance](thermal_curvature_covariance.md) $\Pi(q)$ of the periodic curl, with $\Pi(0)=I_6/3$. For $X=S,T,\chi$ put $L_X=L_{X,0}$ for the currents and $L_\chi(p)=\Gamma_p$. The limiting entry in row $R=1,\gamma_0$ is

$$
 \frac1{N^5}\sum_{\boldsymbol q,q_0,k_0\ {\rm modes}}
 e^{it(k_0+q_0)} f_X(k_0,q_0)
 \sum_{p\ {\rm planes},\,p'\ {\rm spatial\ planes}}
  v_p(q)v_{p'}(q)\Pi_{pp'}(q)\,
 \frac14\operatorname{tr}\big[R L_X(p)G(k,m)(-\Gamma_{p'})\big],    \tag{4}
$$
where $f_\chi=1$. The source-side matrix is $C^{-1}\Gamma_{p'}^TC=-\Gamma_{p'}$. The point-split current and its backward derivative give exactly

$$
 f_S=f_T=(1-e^{-i(k_0+q_0)})(e^{ik_0}+e^{iq_0})/2
                 =i(\sin k_0+\sin q_0).                           \tag{5}
$$
The spin matrix $R L_T(p)$ for the temporal row is $\gamma_0\gamma_j$ for an electric plane. Its trace against a scalar times a magnetic $\Gamma_{p'}$ is zero. The vector numerator gives an odd Clifford trace. Thus the limiting temporal projection of $T$ is identically zero for every $m$.

To justify (4) in the signed integral, expand each clover into its four plaquette terms and its based transports. Each product of two clovers divided by $g^2$ costs at most $C_N S_W/g^2$. The [center estimate](thermal_center_limit.md) with half the action shows its integral off any fixed neighborhood of the central seams tends to zero. In a center neighborhood the free antiperiodic propagator at the seam is invertible uniformly on $|m|\le1/2592$. The polynomial two-field minor and its mass derivative converge there to their central values after normalized integration against the two curvatures: uniform continuity first makes the replacement error arbitrarily small, and the $S_W/g^2$ moment is bounded. The same argument replaces the adjoint transports in the clover and in (2) by their central values. Every central seam has the same free adjoint propagator and Pfaffian, and the latter cancels against the signed partition. The curvature covariance gives the remaining contraction. Equicontinuity in $m$ on the compact interval follows by the same bound on the second mass derivative of the finite polynomial minors. This proves convergence of all six projected entries in $C^1$ on the full interval, including the original singular strata.

## Interval certificate and simple zero

Use subscripts $1,\gamma$ for the scalar and temporal projections of the limiting entries. Evaluation of (4) gives uniformly on $|m|\le1/2592$

$$
 t'_1<-10^{-8},\qquad t'_\gamma=0,\qquad
 h_\gamma>6\,10^{-7},\qquad \frac{d}{dm}s_\gamma>6\,10^{-7}.
$$
At the two rational masses $s_\gamma(-1/5800)<-1.50\,10^{-12}$ and $s_\gamma(-1/6000)>2.29\,10^{-12}$. The Ward mass at bare zero satisfies $0.00017010<b(0)<0.00017014$ in the weak-coupling limit. These strict inequalities are bounds on the full sums in (4). [Interval certificate](certify_separated_ward.py) · [Direct complex replay](ward_matrix.py)

In the certificate the 32 Fourier angles in time are summed independently at each spatial momentum after expanding the spin trace. Spatial signed permutations reduce to ordered coordinate magnitudes with their exact multiplicities. The trigonometric tables at multiples of $\pi/32$ use four half-angle square roots starting at zero, bounded above and below by integer square roots at scale $2^{160}$. The Chebyshev recurrence and reflection give the remaining entries. Interval products, divisions and pairwise sums round outward in binary64. For $x=2592m$, the first eight Taylor coefficients of the inverse scalar denominator are obtained recursively from

$$
 u_0=D^{-1},\qquad u_{-1}=0,\qquad
 u_j=-D^{-1}(2W u_{j-1}/2592+u_{j-2}/2592^2),\qquad D=W^2+\sum_i\sin^2 k_i.
$$
Each spin-projected entry has at most $18$ plane pairs, $|f_X|\le2$ and $|v_pv_{p'}\Pi_{pp'}|\le1$. At bare zero the free singular gap at all these momenta exceeds $9/100$ as checked explicitly. With $u=100/(9\cdot2592)$ the remainder from terms above degree seven and its mass derivative are therefore bounded respectively by

$$
 36\frac{100}{9}\frac{u^8}{1-u}<10^{-14},\qquad
 36\left(\frac{100}{9}\right)^2\frac{8u^7}{(1-u)^2}<10^{-10}
$$
by the geometric series of the original matrix inverse. The verifier adds these errors to its Horner enclosures on the entire mass interval.

The limiting determinant with columns $t',h$ is $t'_1h_\gamma$, bounded away from zero. The same holds in the original signed ensemble for sufficiently small $g$ by $C^1$ convergence. The zero condition reduces there to $s_\gamma-t'_\gamma s_1/t'_1=0$. This function tends in $C^1$ to $s_\gamma$ with strictly positive derivative, so it has exactly one simple zero on the stated interval and the zero converges to the bracket (1). Its analyticity at each sufficiently large finite $\beta$ follows by finite-dimensional compact integration and the implicit function theorem. None of these fixed-torus estimates controls how small $g$ must be on a growing physical lattice.
