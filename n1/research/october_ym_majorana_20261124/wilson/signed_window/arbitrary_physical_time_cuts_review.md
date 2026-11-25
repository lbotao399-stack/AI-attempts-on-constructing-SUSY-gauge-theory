# Physical time-cut total variation and approach to the thermal antipode

Independent check of the [signed Wilson time-cut estimate](arbitrary_physical_time_cuts.md). At $k$ distinct spatial-link readouts take the cyclic time gaps $n_j$ from that estimate, whose sum is $n$. Inserting arbitrary slice multipliers between the Gauss-projected kernels recovers product gauge tests by first averaging each test over its slice gauge rotations. The same applies to a multiplier times an original gauge-invariant fiber source. Thus rectangle measures agree with the physical marginal at every cutoff. Finite total variation then extends agreement to joint measurable tests. A charged interval uses a different transfer sector.

The matrix trace of a kernel product with $k\ge2$ has modulus bounded by the product of all kernel Hilbert–Schmidt norms and all source operator norms. Two Hilbert–Schmidt factors suffice by the trace inequality and every other operator norm is bounded by its Hilbert–Schmidt norm. The same inequality on nonnegative scalar simple kernels, followed by increasing approximation, bounds the integral of the product by the product of the full Hilbert–Schmidt norms. Since their squares are $\operatorname{Tr} T_m^{2n_j}$, this gives precisely the density-matrix bound in the cited theorem.

In the magnetic trial the denominator is $Z_s(\beta)$ and the numerator integrates $e^{-\beta E_s(u)-\beta E_s(v)}K_\beta(u,v)$. The near-diagonal electric event has conditional probability $e^{-CM}$ or more and $E_s(v)\le 2E_s(u)+CM/\beta$. The ratio is therefore bounded below by $e^{-CM}\lambda_1(\beta)^{3M}Z_s(3\beta)/Z_s(\beta)$. The spatial tree leaves $2M+1$ links, whereas the upper integral retains $2M-2$ independent faces. Each group ball and each one-face integral cost the power $\beta^{-3/2}$, giving the asserted $\beta^{-9/2}$ loss.

For the two-step upper trace, min–max applies before taking the power. In the pure comparison the Gauss integral retains its positive gauge density, and the spectator character is bounded by the full Fock dimension. On the two-layer rectangle the $3M$ ordinary interlayer faces, $M-1$ seam faces, and $2(M-1)$ spatial base faces total $6M-3$. The seam faces reconstruct the vertical closing links along the spatial tree even when there are just two time layers. Hence
$$
 \operatorname{Tr} T_m^2\le e^{CM}\beta^{-9M+9/2},\qquad
 \|T_m\|^2\ge e^{-CM}\beta^{-9M-9}.
$$
Any common transfer normalization cancels from their ratio.

For $n>2$, write $\rho=T_m^n/\operatorname{Tr}T_m^n$ as in the theorem. Spectral Hölder makes $a\mapsto\log\operatorname{Tr}\rho^a$ convex. Its value is zero at $a=1$, nonpositive for $a\ge1$, and at most $CM+(27/2)\log\beta$ at $a=2/n$. Interpolating each gap separately bounds the joint total variation by
$$
 \left(\prod_{j\ {\rm selected\ slices}}\|O_j\|\right)
 \exp\!\left[
    \frac{CM+(27/2)\log\beta}{2(n-2)}
    \sum_{j\ {\rm cyclic\ gaps}}(n-2n_j)_+
 \right],
$$
where $x_+=\max(x,0)$. For two gaps $n/2\pm d$ this costs at most $[CM+(27/2)\log\beta]|d|/(n-2)$ in the logarithm. It vanishes exactly at the antipode. On isotropic physical refinement, for every fixed integer or half-integer offset $d$, the cost is at most $C_d N^2$.

**The original Ward fit.** I independently checked the [single magnetic spectator at the antipode](thermal_antipode_ward_rank.md). The temporal reflection lift preserves the Majorana bilinear, reverses the temporal gamma and maps the two equal split-current summands into each other. With one thermal seam sign the scalar spin projection is odd about $N/2$ and the temporal gamma projection is even. The original two-projection denominator therefore vanishes identically at the antipode on every even lattice. At a nearby distinct time $t=N/2-d$ the ordered free limiting summand is $-r^2\sinh(2rd/N)/\sinh r$ for $r$ the Euclidean length of the nonzero spatial mode $2\pi n$. Dividing the exact lattice sine by $d$ first gives the limiting summand $-2r^3/\sinh r$ for the $N^6/d$ normalization. The exponential thermal majorant also controls the mass derivative on bounded rescaled mass intervals. This checks the distinct-time simple zero on the stated very weak simultaneous trajectory.

For $m=-cK/\log N$ the two unnormalized original fit determinants are real analytic in $K>0$ at fixed $N$ by compact integration. The normalized weak-torus mixing, mass projection and fitted bare-zero-mass coefficient have strictly nonzero values on each side of the antipode. Thus each determinant is a nonzero real-analytic function and its positive real zeros are discrete. The countable union over cutoffs gives the generic-$K$ existence and nonvanishing fit at each sufficiently large cutoff. At fixed regular $K$ each determinant is a polynomial in $m$ of degree at most $12N^4-2$ by two original Majorana cofactors. This yields the stated mass exception count. Neither argument fixes the sign at a prescribed physical coupling on opposite sides of an interacting critical mass.
