# Six plaquette energy deviations at every Majorana source order

OpenAI Codex for Li Botao, October recovery #85 and Wilson B08. On the fixed-period October meshes, let $N$ be the fine side, $V=N^4$, and $\beta$ the original Wilson stiffness. For each of the six oriented coordinate planes $P$, let $E_P$ be its sum of fundamental plaquette prices $1-\operatorname{tr}_{\mathbf2}(U_P)/2$. Each plane is counted once with the positive orientation. The pure partition at plane stiffnesses $\beta\lambda_P$ is $Z_{\rm g}(\lambda)$. For $0\le k\le6V$, $F_k(m)$ is the product of the largest $6V-k$ paired singular amplitudes of the thermal Wilson–Majorana matrix at mass $m$. This is the comass of its original complementary tensor of degree $2k$. Its value on the identity field is $F_k^{\rm flat}(m)$. Use the positive measure proportional to $F_k(m)$ times the original Wilson weight. All limits below hold for every sequence of degrees and every real sequence $m\to0$, including $m=0$. [Source tensor and spin seams](funded_wilson_pfaffian_sandwich.md) · [October finite Wilson law](../../october/selected_lattice_curvature.md)

### Pressure of the positive source norm

At each compact rectangle of positive plane multipliers, uniformly in $\lambda$ and the source degree,
$$
 \frac1V\log\frac{\mathbb E_{{\rm g},\lambda}F_k(m)}{F_k^{\rm flat}(m)}\longrightarrow0.       \tag{1}
$$
Here $\mathbb E_{{\rm g},\lambda}$ denotes expectation under the pure normalized probability at those multipliers. To prove the bound for small $k$, put $v=2\max(\beta^{-1},|m|)$. The Wilson scalar part at zero mass is positive semidefinite. Thus
$$
 D_W(v)^*D_W(v)-D_W(m)^*D_W(m)
 =(v-m)[D_W(0)+D_W(0)^*+(v+m)I]\ge0.
$$
Every singular amplitude at $v$ is at least $v$. Since $\|D_W(m)\|\le13$ eventually, the fieldwise lower and upper bounds, then integration, give
$$
 13^{-k}\, Z_m(\lambda)/Z_{\rm g}(\lambda)
 \le \mathbb E_{{\rm g},\lambda}F_k(m)
 \le v^{-k}\, Z_v(\lambda)/Z_{\rm g}(\lambda).
$$
The left uses the absolute Pfaffian under the integral before bounding it by the positive oriented partition $Z_m(\lambda)$. On the flat thermal field the same inequalities hold with the absolute free Pfaffian at $m$ and the free Pfaffian at $v$. For both masses all four vacuum log pressures divided by $V$ have the same free mass-zero limit, uniformly on the stiffness rectangle. For the flat lower this also follows from the free symbol: near the origin the singular amplitude dominates a constant times the momentum norm, and away from the origin the Wilson scalar removes the other corners. The antiperiodic time mesh and the four-dimensional count give uniform integrability of its negative logarithm. For $k\le K V/\beta$ at fixed $K$, the two order-dependent log errors per site are bounded by $K(\log 13+\log\beta)/\beta$. This proves (1) in this range. [Anisotropic signed and positive vacuum pressures, equation (1)](../signed_window/physical_pfaffian_mass_pressure.md)

Write $E$ for the total of the six $E_P$. For multipliers in the rectangle with common lower bound $a>0$, the pure probability of $E>JV/\beta$ is at most $\exp[(-aJ/2+C)V]$. Indeed apply Markov to $e^{a\beta E/2}$ and the pure pressure ratio at multipliers $\lambda_P-a/2$. On the complementary action cap, the transported momentum packets and the thermal grid give a coupling of the two ordered lists of singular pairs with mean squared difference at most $C_J\beta^{-1/2}$, uniformly for $|m|\le1/4$. The Wilson square there gives the fraction below amplitude $u\le1$ at most $C_J(u^4+\beta^{-1}+V^{-1})$, on either list. In that square $2(1+m)W$ dominates the covariant half-Laplacian $W$ after removing the curvature subspace of dimension at most $C(1+E)$. The remaining scalar heat bound at energy $C u^2$ gives the fourth power. [Packet residual and curvature rank](all_mass_source_spectra.md) · [Ordered pairing and inverse-square integral](funded_wilson_pfaffian_sandwich.md)

Choose $K$ sufficiently large for this $J$. When $k>K V/\beta$, the retained amplitudes are at least $\beta^{-1/4}$ and their mean inverse square, with respect to the full list, is bounded by $C_J$. Applying $|\log s-\log s'|\le |s-s'|(s^{-1}+{s'}^{-1})$ and Cauchy–Schwarz gives $|\log(F_k/F_k^{\rm flat})|\le C_J V\beta^{-1/4}$ on the cap, including the empty product. On the whole space $F_k\le13^{6V}$ and $F_k^{\rm flat}\ge e^{-CV}$ by the flat bound above. Choose $J$ first so the contribution off the cap to the normalized upper is exponentially small, then take its $K$ for both ranges. The cap alone supplies the lower. This proves (1) for all degrees also when the mass tends to zero arbitrarily slowly.

### Rate of the six energies

At the unit multipliers take the vector of scaled energies $\beta E_P/V$. Its speed-$V$ large-deviation rate at any strictly positive vector $y$ is
$$
 \sup_{\lambda_P>0}
 \left\{\sum_{\substack{P\\\mathrm{six\ planes}}}(1-\lambda_P)y_P-p(\lambda)\right\},\qquad
 p(\lambda)=-\frac32\int_{[-\pi,\pi]^4}
 \log\det_{\operatorname{ran}\Pi(k)}
 (\Pi(k)\Lambda\Pi(k))\,\frac{d^4k}{(2\pi)^4}.                         \tag{2}
$$
Here $k$ inside the integral is Fourier momentum, $\Pi(k)$ is the lattice curl projection for one Maxwell color, and $\Lambda$ is diagonal on plaquette planes with entries $\lambda_P$. The rate is infinite if any coordinate is nonpositive. Its unique zero is $y_P=3/4$ on all six planes. Equation (2) gives the closed-set upper and open-set lower for the positive source law along every allowed mass and degree sequence. Extending the histories by any prescribed finite sequence of the normalized October gauge transitions preserves the fine-field marginal exactly. [Pure pressure, strict Hessian and range of the gradient](../../october/funded_isotropic_tuning.md)

In fact multiplying the comass probability by $\exp[\beta\sum_P(1-\lambda_P)E_P]$ changes only the plane multipliers. The two flat factors in (1) cancel because the mass and degree are held fixed in each finite ratio. The limiting logarithmic moment per site is $p(\lambda)$, locally uniformly on the positive octant. Exponential Markov bounds for each multiplier and a finite cover give the compact-set upper. Choosing all multipliers equal to $1/2$ gives exponential tightness and hence the closed-set upper. If $y_P=0$, hold the other multipliers at one and increase $\lambda_P$. At almost every momentum the compressed determinant is $1+(\lambda_P-1)\|\Pi(k)e_P\|^2$, with $e_P$ the coordinate unit vector of that plane and the squared projection strictly positive. Thus $p\to-\infty$ by monotone convergence. A negative coordinate is outside the physical support and has infinite dual cost by the same tilt.

For $y_P>0$ in every plane the cited gradient theorem gives the unique $\lambda$ with $-\partial_{\lambda_P}p=y_P$. Under this tilted probability each coordinate concentrates exponentially in every fixed neighborhood of $y_P$. To see this, shift its own multiplier by a sufficiently small positive or negative amount and use differentiability of $p$ in the two Markov bounds. Undo the tilt inside a ball about $y$, then shrink the ball. This gives the matching open-set lower. The argument only uses tilts with strictly positive multipliers.

For the total $\beta E/V$ the rate at $x>0$ is explicitly
$$
 x-\frac92-\frac92\log\frac{2x}{9}.
$$
Indeed the common multiplier gives $p(\lambda)=-(9/2)\log\lambda$ by the rank-three curl, and $\lambda=9/(2x)$ attains the one-dimensional supremum. The same tilt concentrates the total at $x$, giving the lower. The rate diverges at $x=0$. It follows, in particular, that a fixed macroscopic difference between the spatial and temporal plane averages has a strictly positive rate. This observable uses bare plaquette prices; the electric and magnetic Ward masses depend on the signed clover insertions.

At $k=0$ the absolute comass weight is $|P_m|$. Equation (1) and the signed vacuum pressure give $V^{-1}\log[\int e^{-\beta E}|P_m|/Z_m]\to0$. The total variation of the oriented, vacuum-normalized measure on every closed energy event therefore has the same large-deviation upper bound. This last estimate also bounds the absolute value of its signed event integral. The two signs required for a physical B08 numerator crossing remain open.

[Independent AI review, including nonunit base multipliers and signed normalization](funded_source_curvature_rate_review.md)

For time-independent spatial stiffnesses, periodizing the fine boxes gives the additive rate for a finite spatial partition. Passing to the weak topology gives the integral rate for the density and a linear cost for its singular part. [Spatial localization and independent derivation](funded_spatial_curvature_rate_review.md)
