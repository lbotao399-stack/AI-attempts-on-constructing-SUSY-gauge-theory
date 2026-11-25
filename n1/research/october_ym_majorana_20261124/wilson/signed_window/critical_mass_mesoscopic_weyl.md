# Four-dimensional Wilson singular-value density at a shrinking resolution

Write $V=N^4$, $\beta=4\log N/K$ on the cubic lattice at fixed $K>0$. At the resolution $t=\beta^{-1/4}$ let the real valence mass $m$ satisfy $m/t\to h\in\mathbb R$. For any $u\ge0$, the original Wilson matrix, with all twelve spin and adjoint-color components counted, satisfies
$$
 \mathbb E\sup_{z\in U(1)^4}
 \left|\frac{\#\{j:s_j(D_{m,z})\le tu\}}{Vt^4}
                -\frac{3}{8\pi^2}(u^2-h^2)_+^2\right|\longrightarrow0.       \tag{1}
$$
Here $z$ is the flat spin twist, $s_j$ are singular values counted with multiplicity and the positive part of $x$ is $\max(x,0)$. The input can be any positive gauge law of relative entropy $o(V)$ to pure Wilson at the same stiffness. In particular (1) holds for the positive matched thermal vacuum and its first complementary comass conditioned on the [physical singular-value event](critical_mass_matched_first_approach.md), at their actual sea mass ($h=0$). It also holds for the [absolute subextensive source comasses](critical_mass_entropy_curvature_moments.md) at arbitrary prescribed vanishing thermal sea mass. For the full signed vacuum in the strict-subpole interval the same expectation follows from its exponentially accurate total-variation comparison and the bound $12/t^4$ on the normalized count. The constant for a real seam when counting each Majorana pair once is $3/(16\pi^2)$.

**Curvature used in the comparison.** Perform $n$ fixed [staple iterations](critical_mass_smoothed_dirac_count.md) on each configuration, with resulting links $U'$. The [entropy and local moment estimate](critical_mass_entropy_curvature_moments.md) gives
$$
 \lim_N \frac1{Vt^4}\mathbb E\sum_{p\;\mathrm{plaquettes}}
        \|I-\operatorname{Ad}U'_p\|^2
   =36\int_{[-\pi,\pi]^4}(1-2W(k)/16)^{2n}\frac{d^4k}{(2\pi)^4}
   =: e_n,\qquad e_n\longrightarrow0.                                  \tag{2}
$$
Here $W(k)$ is the free Wilson half-Laplacian symbol. For a positive link $e$ write $b_e=\|\operatorname{Ad}U'_e-\operatorname{Ad}U_e\|$. At fixed $n$, the spatial averages over all links satisfy $\mathbb E\sum_e b_e^2/V=O_n(t^4)$ and $\mathbb E\sum_e b_e^4/V=o_n(t^4)$. The proof below only needs these translation averages, so a gauge law can first be averaged over the lattice translations and vertex gauge transformations. Convexity of entropy preserves its bound, and all spectral counts in (1) are invariant under these operations.

**Lower bound from local plane waves.** Let $R=\lfloor L/t\rfloor$ with fixed $L\ge1$. Choose a real cutoff supported in the box of radius $R$, obtained by sampling a fixed smooth bump supported in the unit box and normalizing its squared site sum to one. Its sum of squared first differences is $O(R^{-2})$. Center one copy at every site $x$. Multiply it by a periodic plane wave of momentum $k$ and a unit spin-color vector. Within that box use coordinate-ordered parallel transport on $U'$ from the center to put this trial vector in the original gauge frame. A scalar site phase removes the physical twist on the box and its nearest-neighbor collar. Extend the section by zero. For each momentum choose a complete orthonormal eigenbasis for the free Hermitian matrix $\gamma_5D_m(k)$, including all colors. For a fixed center, the sum over all momenta and basis vectors of the trial rank-one operators, divided by $V$, is multiplication by the squared bump. Indeed the spin-color basis resolution at each momentum is identity, and the Fourier sum is the site identity. Summing over centers gives the full identity. The local frame and twist phase used here are independent of the momentum.

In the frame centered at $x$, the adjoint chord of an individual smoothed bond relative to identity at displacement $y$ is bounded by the sum of at most $C(1+|y|)$ translated plaquette chords. To fill the bond loop, move its extra step through the subsequent coordinate segments of the canonical path. Every displacement here is $O(R)=o(N)$ and no path winds. Cauchy–Schwarz and averaging over all centers bound the mean squared chord by $C(1+R)^2$ times the spatially averaged sum of squared smoothed plaquette chords per site. The coordinates and the path fillings are fixed before this average. Right or left unitary factors in each face product preserve its chord. For the original hopping add $b_e$ at this bond. For a normalized trial vector $v$ at a free eigenvalue $\lambda(k)$, there are only eight hopping terms in $(\gamma_5D_{m,z}-\lambda(k))v$. The cutoff differences, smoothed bond chords and displacement to the original bonds therefore give, uniformly in $z,k$ and the choice of spin eigenvector,
$$
 \limsup_N\frac1{Vt^2}\mathbb E\sum_{x\;\mathrm{centers}}
                    \|(\gamma_5D_{m,z}-\lambda(k))v_x\|^2
            \le C(L^{-2}+L^2e_n).                                     \tag{3}
$$
The upper bound before expectation is a twist-independent function of the spatially averaged squared chords and link displacements. In particular it holds also for a twist chosen after seeing the field.

Fix $0<s<u$. Each trial with $|\lambda(k)|\le ts$ loses squared norm at most its squared residual divided by $t^2(u-s)^2$ upon projecting on $|\gamma_5D_{m,z}|\le tu$. On a flat field,
$$
 |\lambda(k)|^2=(m+W(k))^2+\sum_{i\;\mathrm{axes}}\sin^2 k_i .
$$
Only the origin of the Brillouin zone contributes at shrinking $t$, since at every other common sine zero $W\ge2$. Near that origin $k=O(t)$ on the sublevel, and with $k=t p$ the squared symbol divided by $t^2$ converges locally uniformly to $h^2+|p|^2$. The rescaled momentum mesh has size $2\pi/(Nt)\to0$. Its sublevel count including multiplicities, divided by $Vt^4$, converges to $12(2\pi)^{-4}(\pi^2/2)(s^2-h^2)_+^2$. The boundary sphere has zero four-dimensional volume, including a point at threshold. The trial resolution of identity bounds the trace of the physical projection from below by the sum of these tested masses with weight $1/V$. Thus the expected positive deficit of the worst-twist count below this flat count is at most its normalized flat count times the error in (3) divided by $(u-s)^2$. First send $n\to\infty$ at fixed $L$, then $L\to\infty$, then $s\uparrow u$. This proves the lower side of (1) in mean; the zero-target case follows by nonnegativity.

**Upper heat bound.** Write $H_0'$ for the smoothed covariant Wilson half-Laplacian with the same twist. For fixed $0<\varepsilon<1/4$, the squared norm inequality for $D=D_{m,z}(U)$ and $D'=D_{m,z}(U')$ gives
$$
 D^*D\ge (1-\varepsilon)(D')^*D'-
      C\varepsilon^{-1}\operatorname{diag}_x
       \sum_{e\ni x\;\mathrm{links}} b_e^2 .
$$
Indeed the norm squared of $(D-D')v$ sums bounded multiples of $b_e^2|v(x)|^2$ at the input endpoints of its hops. The [local Wilson-square expansion](../mass_root/wilson_curvature_singular_rank.md) gives $(D')^*D'\ge2(1+m)H_0'+m^2I-V'$ with $V'(x)$ a fixed multiple of the sum of the smoothed plaquette chords within distance three. The expansion at zero plus $2mH_0'+m^2I$ proves this at either sign of $m$. Put $B(x)=(1-\varepsilon)V'(x)+C\varepsilon^{-1}\sum_{e\ni x}b_e^2$. Remove the negative spectral subspace of $\varepsilon H_0'-B$. Its dimension is bounded by
$$
 C_\varepsilon\left(1+\sum_{p\;\mathrm{plaquettes}}
        \|I-\operatorname{Ad}U'_p\|^2+\sum_{e\;\mathrm{links}} b_e^4\right).
$$
In fact the finite-volume [dimension-four eigenvalue bound](../mass_root/wilson_curvature_singular_rank.md) applies to $H_0'+N^{-2}I$ and scalar potential $B/\varepsilon+N^{-2}$. Its constant is independent of the twist by heat domination. On the complementary subspace,
$$
 D^*D\ge [2(1-\varepsilon)(1+m)-\varepsilon]H_0'
                                +(1-\varepsilon)m^2 I
$$
as quadratic forms. The min–max bound on every sublevel therefore costs at most the removed rank, with a fieldwise upper for that rank independent of $z$.

For every $a>0$ integrate the sublevel upper against the exponential weight to bound $\operatorname{Tr}\exp(-aD^*D/t^2)$. The removed rank costs at most itself. The covariant heat trace is at most twelve times its scalar periodic counterpart, by the path expansion with unitary transports. The scalar eigenvalues are $W(k)$ and the coefficient in square brackets tends to $2-3\varepsilon$. Gaussian domination $W(k)\ge c|k|^2$ on the centered zone justifies the rescaled Riemann limit, including the tail uniformly in $N$. Equations (2) and the fourth-moment bound make the expected rank cost after division by $Vt^4$ at most $C_\varepsilon e_n$ in the upper limit. Send $n\to\infty$, then $\varepsilon\downarrow0$. This gives
$$
 \limsup_N \frac1{Vt^4}\mathbb E\sup_z
       \operatorname{Tr}\exp(-aD^*D/t^2)
   \le \frac{12}{(2\pi)^4}\int_{\mathbb R^4}
                       e^{-a(|p|^2+h^2)}\,d^4p .                       \tag{4}
$$

**Recovering each sublevel.** For a nonnegative variable $v$ write $F(v)=3(v-h^2)_+^2/(8\pi^2)$ and $F_{N,z}(v)$ for the normalized count through $t\sqrt v$. The right side of (4) equals $\int_0^\infty a e^{-av}F(v)\,dv$. The same integral applied to $F_{N,z}$ is exactly the normalized heat trace. The lower argument gives $\mathbb E\sup_z(F(v)-F_{N,z}(v))_+\to0$ at each $v$, dominated by $F(v)$ in this weighted integral. At fixed $v_0$ choose a twist maximizing $F_{N,z}(v_0)$, independently of the integration variable $v$. This choice can be measurable: each condition that the ordered singular value is at most threshold is a compact-valued closed test on the twist torus, and its nonempty sections admit measurable selection. Equivalently one may take the least upper count with a compact maximizing section. For this single chosen twist the expected integral of the positive excess above $F$ tends to zero by (4) and the integrated deficit bound. On $[v_0,v_0+\ell]$ monotonicity bounds that excess from below by $(F_{N,z}(v_0)-F(v_0+\ell))_+$. First take $N\to\infty$, then $\ell\downarrow0$ using continuity of $F$. This proves the upper side of (1) at every $v_0\ge0$, including the mass threshold.
