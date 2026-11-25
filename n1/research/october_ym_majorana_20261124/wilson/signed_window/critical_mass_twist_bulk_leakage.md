# A physical-window Wilson singular vector outside the strong-curvature clusters

Fix the independent strict-subpole sea and valence margins and any $K>0$ on the compatible periods of the [mass-sweep theorem](critical_mass_twist_mass_sweep.md). Write $\delta=A\sqrt{\log\beta/\beta}$ with its sufficiently large fixed $A$. Fix also a fundamental plaquette defect threshold $0<\rho<2$. Let $B$ be the set of vertices incident on plaquettes with defect at least $\rho$. There is an exponent $a=a(K,\rho)>0$ such that the following holds on one original gauge event of asymptotically full weighted mass, uniformly in the given signed sea interval and all sixteen real seams, and in pure gauge. For some mass $-\delta<w<-b_{\rm val}/\beta$, some unitary twist and a normalized eigenvector $u$ of the Hermitian Wilson operator $\gamma_5D_{w,z}$,
$$
 |\text{eigenvalue of }u|\le 1/N,\qquad
 \|\mathbf1_{\{d(\cdot,B)>N^a\}}u\|\ \ge\ \frac{c}{\delta N^5}.
 \tag{1}
$$
Use $d(x,\varnothing)=\infty$. At each target spin twist there is a unit vector with the same sitewise norms and Wilson residual at most $(1+4\pi)/N$, at this same mass. The polynomial lower bound in (1) excludes exponential confinement of all physical-window states to the fixed-strength rough faces through the entire mass interval. It permits a state centered in the smooth region.

**Two spatial scales.** Set $T=\lceil4N^a\rceil$. The [signed cluster estimate](critical_mass_subpole_curvature_clusters.md) for fixed $\rho$ gives face density at most $N^{-\kappa}$ with exceptional weight $o(1)$ for any $0<\kappa<4\rho/K$. Choose $a>0$ with $8a<\kappa$ and $8a<2\rho/K$, also $a<1/2$. Join the strong rough faces at distance at most $10T$. The exact fixed-$j$ bound for $j$ simultaneous rough faces and a rooted depth-first traversal of a spanning tree give total cost at most
$$
 N^{4+8aj-2\rho j/K+o(1)}+N^{4+8aj+o(1)}e^{-c\beta^2}
$$
for occurrence of a connected $j$-set. Choose fixed $j$ making the first exponent negative. Each component then contains fewer than $j$ faces and its $2T$ collar fits in one torus chart, disjoint from the other collars. Their total site fraction is at most $C T^4 N^{-\kappa}$. In the corresponding [adapted twist frame](critical_mass_sparse_twist_index.md), the site phase coordinates $l_\mu$ have size at most $CT$, support in these collars, and edge differences at most $C$. The constants may depend on the fixed $j$. Each $W_\mu=N\partial_{\theta_\mu}(\gamma_5D_{w,z})$ is bounded by $C$ and vanishes on inputs within distance $N^a$ of $B$. This frame is independent of the mass. The smaller-scale rough sets of the mass-sweep theorem are used only to evaluate the starting endpoint.

**Endpoint comparison at width $1/N$.** Use a smooth transition $f$ from one to zero in $(-1/N,1/N)$, equal to the negative spectral step at all other energies in the common spectral interval. Use the compact outer cutoff and differentiated Fourier representation of the mass-sweep theorem, so that $\int |t\widehat f(t)|\,dt\le C N$. For $F=f(H)$ write its four-form as the standard Chern constant times $\operatorname{Tr}[F(d_\theta F)^4]$, with $H=\gamma_5D_{w,z}$. At $w=-\delta$ the integral in the fine adapted frame of the mass-sweep theorem has absolute value $3+o(1)$ also for this narrower $f$. Indeed for $L=\mathbf1_{[-\delta/8,\delta/8]}(H)$ there $\|W_\mu L\|\le N^{-10}$ and $\operatorname{rank}L\le C V\beta^{-50}$. In $N\partial_\mu F$ all blocks touching $L$ cost at most $CN\|W_\mu L\|$ by the differentiated Fourier representation and its adjoint. On the remaining block the same-sign compression vanishes; the opposite-sign divided difference is the Sylvester inverse of a pair of positive absolute energies, both at least $\delta/8$, and costs at most $C\|W_\mu\|/\delta$. The difference from the coarse energy transition of width $\delta/8$ has rank at most $2\operatorname{rank}L$ in derivatives, and rank at most $\operatorname{rank}L$ in values. Telescoping its four-form costs $C\beta^{-50}(1+h/\delta)^4=o(1)$, where $h\le C\beta$ is the fine-frame cluster size.

In the uniformly distributed frame at the same endpoint the conjugated angular derivative differs from the previous derivative by $i[l_\mu,F]$, up to sign, in the units $N\partial_\mu$. This follows by differentiating the actual site conjugation. The commutator has rank at most twice the number of spin-color degrees in the support of $l_\mu$ and norm at most $2\|l_\mu\|$. For the fine frame, its relative rank is $O(R^4\beta^{-50})$, and its norm is $O(hR)$ with $R\le\beta^3$, $h\le C\beta$. The fine and uniform derivative norms at $-\delta$ are both $O(1+hR+h/\delta)$. Thus the integrated difference of endpoint traces tends to zero. In particular the uniform-frame endpoint derivatives have norms bounded by a fixed power of $\beta$.

Repeat the commutator comparison between the uniform frame and the fixed-strength frame of radius $T$. Its relative rank is now $O(T^4N^{-\kappa})$, and its norm $O(T)$. Telescoping the four derivatives costs at most
$$
 C T^4 N^{-\kappa}\big(T+\operatorname{poly}(\beta)\big)^4=o(1)
$$
because $8a<\kappa$. Both frames have twist-independent transition matrices. Thus the narrow four-form in the fixed-strength frame has absolute endpoint integral $3+o(1)$. At $w=-b_{\rm val}/\beta$ the [unmarked half-plane bound](critical_mass_signed_half_plane.md) provides a gap $c_b/\beta>1/N$ continuing to positive mass. Here $F$ equals the negative projector in all frames and the Chern character is zero.

**Current carried outside the strong collars.** On the cylinder between these two endpoints set $L=\mathbf1_{[-1/N,1/N]}(H)$, take the full exterior derivative $d$, and use the fixed-strength frame throughout. The difference of endpoint integrals is the integral of the same Chern constant times $\operatorname{Tr}[(dF)^5]$. In each ordered trace there is one mass derivative and four angular ones. Insert $L+(I-L)$ between each two factors. The all-high term vanishes because on the high subspace each derivative joins opposite signs, which cannot close an odd cycle. Every other term has a low projection adjacent to at least one angular derivative, since only one of the five derivatives is in the mass direction. The differentiated Fourier formula gives
$$
  \|(N\partial_\mu F)L\|_1\le CN\|W_\mu L\|_1,
 \qquad \|N\partial_\mu F\|\le CN,\qquad
 \|\partial_w F\|\le CN ,
$$
where $\|\cdot\|_1$ is the trace norm. In the first bound the right propagator commutes with $L$; the adjoint gives the version with $L$ on the left. Four factors $1/N$ in the unscaled angular derivatives give $V^{-1}$. The endpoint difference is bounded below by two for sufficiently large $N$. Integrating over the fixed angular volume gives at some interior mass and twist
$$
   \sum_{\mu\;\mathrm{axes}}\|W_\mu L\|_1
              \ge c\,\frac{V}{\delta N^5}.
$$
In any orthonormal eigenbasis for $L$ the summand is at most the sum of $\|W_\mu u\|$ over these eigenvectors, by the rank-one trace-norm bound. Since $\operatorname{rank}L\le12V$, some eigenvector and axis have $\|W_\mu u\|\ge c/(\delta N^5)$. The support and norm of $W_\mu$ prove (1). The positive half-plane end is gapped, and the integrated lower bound yields an interior point. Distributed twist changes cost at most $4\pi/N$ in the original frame; conjugating back only multiplies the vector by sitewise phases.

For each prescribed sea sequence the usual $1/N$ mass mesh and positive-lift comparison consequently give one deterministic mesh mass, common to all sixteen real seams, at which an approximate vector with the same tail in (1) and residual $(2+4\pi)/N$ exists for every target twist with original oriented weight at least $(1-o(1))/(2+N\delta)$. The pointwise norm requirement is preserved when increasing the residual under a mass change. The mesh events are measurable by compactness of the finite-dimensional unit sphere and twist torus, with the finitely many possible sets $B$.
