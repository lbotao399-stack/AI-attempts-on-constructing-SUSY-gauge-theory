# Electric and magnetic energy response of the original overlap integrals

Issue #305, C14 and the thermal electric/magnetic response. Li Botao, operator. OpenAI Codex, derivation. Use the running torus, vacuum and physical sources of the [electric small-deviation calculation](electric_energy_small_deviations.md). Denote the sum over the three spatial plaquette orientations by $E_{\rm mag}$, so $E=S_W/4=E_{\rm el}+E_{\rm mag}$. For $e,h>0$ let $Z_W(e,h)$ be the integral with its original collars and density $W$, replacing only the scalar-removed Wilson weight by $\exp[-\beta(eE_{\rm el}+hE_{\rm mag})]$. The physical point is $(1,1)$. Use $W=p_0,T_B,1$ or $p_m$ with $0\le m\le M/N$ for fixed $M$. Define the wave-vector weight
$$
 w(k)=\frac{\sin^2(k_4/2)}
            {\sum_{\mu\ {\rm axes}}\sin^2(k_\mu/2)},\qquad
 d\kappa=\frac{d^4k}{(2\pi)^4},\qquad k\in[-\pi,\pi]^4 .
$$
Its value at the origin is immaterial. Uniformly on each compact positive coefficient rectangle, with the same limit for all these densities,
$$
 \lim_{j\to\infty}\frac1V\log\frac{Z_W(e,h)}{Z_W(1,1)}
 =-\frac32\log e-3\int\log[ew(k)+h(1-w(k))]\,d\kappa .
 \tag{1}
$$
At the physical point the mean rescaled electric and magnetic energies per site both tend to $9/4$. Their joint leading response is nonsingular. In particular equality of the leading electric and magnetic means alone does not bound the integrated physical source ratio.

### Open-box comparison with two coefficients

In the [scalar-removed open chart](open_box_pressure.md) use on the internal real face space the diagonal multiplier equal to $e$ on mixed faces and $h$ on spatial faces. In each colour the quadratic exponent becomes $-\beta\langle BX,\operatorname{diag}(e,h)BX\rangle/2$, where $BX$ is the oriented open curl of tree-fixed edge logs. On a compact positive rectangle the two extrema of $e,h$ bound the quadratic form relative to the isotropic curl in both directions. The good-box action Taylor error is multiplied by at most $\max(e,h)$ and the one-bad-face exponent by at least $\min(e,h)$. The tree variance and boundary penalty estimates use the lower quadratic bound, and the price of joining the boxes uses the upper one. Hence the log error between the pure integral and the corresponding product of open Gaussians is $O(V\beta^{-1/40})$ uniformly on that rectangle, with the same boxes of side between $\lfloor\beta^{1/32}\rfloor$ and twice that length at both couplings.

For the [relative fermion pressure](massless_relative_pressure.md), the radial Pfaffian estimate on the joined chart is independent of the coefficients. Under radial shrinking the anisotropic positive quadratic form still decreases. For the upper bound, the displaced singular-value estimate on the shell $\beta E\le A V$ is unchanged. Outside it the anisotropic pure law assigns probability at most $\exp[-\min(e,h) A V/2]Z_1(e/2,h/2)/Z_1(e,h)$. The log of this last partition ratio is $O(V)$, by the preceding open-box comparison and the exact scaling by two of its Gaussian form. Thus $A$ may be taken large enough to absorb $p_0(1)^{-1}\le 2^{12V}$. The capped products, fixed-rank source estimate and positive mass estimate of that proof apply verbatim. This gives the common free Pfaffian in the three fermionic log integrals with error $O_M(V\beta^{-1/40})$. It cancels in (1).

### The three curl polarizations

In one colour let $P$ be the orthogonal projector onto the full periodic curl range, and $P_{\rm box}$ the projector onto the open curl ranges embedded by zero on crossing faces. Dropping $q=O(V/\lfloor\beta^{1/32}\rfloor)$ face coordinates takes the periodic range onto the open range: internal edge fields extend to periodic ones, and tree fixing subtracts only a gradient. The two ranges have a common subspace of codimension at most $q$ in each, as in the [joint Wilson loop proof](running_local_wilson_law.md). The ratio of one-colour box Gaussian integrals is the inverse square root of the determinant of the coefficient multiplier compressed to the open range; this follows by the change to the isotropically orthonormal curl coordinates. For either range, take the determinant by adjoining an orthonormal basis to that of the common subspace. The Schur complement of the common block has spectrum between $\min(e,h)$ and $\max(e,h)$, since its inverse is a compression of the inverse of the positive matrix. Thus changing ranges costs at most $Cq$ in the log ratio. The three colours multiply the log determinant by $-3/2$.

On a nonzero periodic momentum $k$, the curl is exterior multiplication by the vector with entries $d_\mu=e^{ik_\mu}-1$. Apply a unitary change of the three spatial axes and a temporal phase to write this vector as $(u,0,0,v)$ with $u^2=\sum_{i\ {\rm spatial\ axes}}|d_i|^2$ and $v^2=|d_4|^2$, $u,v\ge0$. These changes preserve the electric and magnetic inner products separately. The edge component in the first-axis/time plane transverse to $d$ has pure electric curl and Rayleigh quotient $e$. The other two transverse components have orthogonal curls, each with squared electric and magnetic lengths $v^2,u^2$ times the squared edge amplitude. All three curls are mutually orthogonal in both metrics. Hence the determinant on this momentum range is
$$
 e\left(\frac{e v^2+h u^2}{u^2+v^2}\right)^2 .
$$
This formula includes $u=0$ or $v=0$ by continuity. The zero momentum has no curl range. Fourier complexification preserves the real determinant and all conjugate momenta are counted on the full periodic grid. The normalized grid sum tends to the integral in (1) by boundedness and continuity off a single point, uniformly on compact parameter rectangles by uniform coefficient Lipschitz bounds. More quantitatively the error is $O(1/N)$ there: for grid cells more than two mesh widths from the origin the gradient in momentum has norm at most $C/|k|$ in periodic distance to zero; summing the cellwise error uses the bounded integral of $1/|k|$ in four dimensions. The center cells contribute $O(N^{-4})$. Consequently the finite log pressure per site in (1) differs from its limit by at most $C_M\beta^{-1/40}$ on every such rectangle.

### Response at the physical coefficient

The finite log pressure per site is convex in $(e,h)$ since its Hessian is a covariance matrix. Its negative gradient gives the two rescaled means $(\beta/V)\langle(E_{\rm el},E_{\rm mag})\rangle_{e,h,W}$. Convex secants of width $\beta^{-1/80}$ in each coordinate and the bounded Hessian of the limit give convergence of each mean with error $O_M(\beta^{-1/80})$ on smaller compact rectangles. At $(1,1)$ the integral of $w$ is $1/4$ by symmetry of the original momentum axes. Formula (1) therefore gives $3/2+3/4=9/4$ and $3(1-1/4)=9/4$ for the two means. The quadratic form of the Hessian of the limiting pressure in any real direction $(a,c)$ equals
$$
 \frac{3a^2}{2e^2}
 +3\int\frac{(a w+c(1-w))^2}{(e w+h(1-w))^2}\,d\kappa .
 \tag{2}
$$
It vanishes only at $a=c=0$. In particular $(e,h)$ is locally determined by the pair of limiting mean energies. For the electric-minus-magnetic direction $(a,c)=(1,-1)$ the limiting pressure curvature at the physical point is $3/2+3\int(2w-1)^2d\kappa$. Its finite symmetric second difference divided by step squared converges to this value at any step tending to zero with $\beta^{-1/40}$ divided by the step squared tending to zero. This statement uses only the proved pressure error; it does not assume convergence of the unaveraged finite-volume Hessian.

For the three fermionic choices, a fixed deviation of either rescaled energy density from its limiting mean has exponentially small weight in original vacuum units at $(1,1)$. Indeed (1) is differentiable there; exponential Markov with a small fixed signed shift gives a strictly negative exponent for each fixed positive deviation, and $\log(Z_W(1,1)/Z_0(1,1))=o(V)$ for the fermionic choices by relative pressure. For pure gauge this last conversion uses its own units, since its normalization lacks the free Pfaffian. For the physical top coefficient the original cutoff-independent ratio on the fields where **both** rescaled energies are within any fixed tolerance of $9/4$ is equivalent to the unrestricted C14 bound at that resolution. The remaining prefactor is beyond the pressure in (1).
