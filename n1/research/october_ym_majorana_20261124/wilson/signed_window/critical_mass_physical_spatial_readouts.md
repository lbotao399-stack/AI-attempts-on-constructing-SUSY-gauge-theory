# Polynomial variation of local spatial-link histories in the physical Wilson sea

In the [one-antiperiodic cubic theory](critical_mass_physical_electric_local_variation.md) fix $k$ distinct observation slices, at arbitrary time gaps including consecutive fine slices. Choose finitely many spatial bonds on each, with total cardinality $q$ fixed. For their original joint signed coordinate marginal at any real $m_N\to0$,

$$
                   1\le\|\sigma\|_{\rm TV}\le C_{q,K}N^{C_{q,K}} .       \tag{1}
$$

Every bounded joint function of the actual spatial link matrices is admitted. The bonds on an individual slice may contain cycles and need not form a connected set. Their locations, times, and separations do not enter the bound.

**The resolved one-slice insertion.** In the electric representation write $L=K_{\rm el}^{1/2}V K_{\rm el}^{1/2}$, where $V$ is the original positive gauge and Fock slice multiplication. For a set of $b$ measured spatial bonds let $x\in SU(2)^b$ denote their coordinates (product probability Haar). The original insertion at fixed $x$ has positive form $L_x=K_{\rm el}^{1/2}V\delta_x K_{\rm el}^{1/2}$, initially on finite spatial harmonics. Average the delta measure over this slice's vertex gauge transformations and compress to the physical space. Each slice can be averaged independently because the readouts contain only spatial links and the original measure is invariant under independent vertex gauges on all spacetime sites. The original joint law still follows on every rectangle and hence on bounded joint tests. The averaged $L_x$ is equivariant and $\int L_x\,dx=L$ on the physical space.

Let $P_{\boldsymbol i}$ be the joint projection prescribing the spins $i_a$ of these $b$ bonds. Delete from $V$ the spatial plaquettes touching these bonds and the spatial fermion hops on them. The resulting $V_{\rm cut}$ is independent of their coordinates and satisfies $e^{-C\beta b}V_{\rm cut}\le V\le e^{C\beta b}V_{\rm cut}$ by [the original finite-rank Fock comparison](signed_electric_casimir_tail.md). On the local spin-$i_a$ Peter–Weyl space the squared norm of evaluation at a fixed group element is $(2i_a+1)^2$. Indeed its orthonormal matrix coefficients are $\sqrt{2i_a+1}$ times the entries of the unitary spin matrix. Tensoring the evaluations with the remaining gauge–Fock Hilbert space preserves their norms. The cut multiplier commutes with them and with $P_{\boldsymbol i}$, and the electric square roots preserve those spin spaces. Applying the two form comparisons on the input subspace gives, uniformly in $x$ before or after the gauge averaging,

$$
 P_{\boldsymbol i} L_x P_{\boldsymbol i}\le
 e^{C\beta b}\prod_{a\;\mathrm{measured\ bonds}}(2i_a+1)^2\,
                 P_{\boldsymbol i} L P_{\boldsymbol i}.               \tag{2}
$$

Positivity of $L_x$ bounds a mixed block by the geometric mean of its two diagonal forms. Consequently on the physical space

$$
 P_{\boldsymbol i} L_x P_{\boldsymbol j}
      =P_{\boldsymbol i} L^{1/2} B L^{1/2}P_{\boldsymbol j},\qquad
 \|B\|\le e^{C\beta b}\prod_{a\;\mathrm{measured\ bonds}}(2i_a+1)(2j_a+1). \tag{3}
$$

Indeed the left bilinear form factors through $L^{1/2}P_{\boldsymbol i}$ and $L^{1/2}P_{\boldsymbol j}$ by (2). Its bounded extension to their range closures, followed by zero on their orthogonal complements, gives $B$. No unbounded inverse of the transfer occurs.

**Retaining the electric probability at every cut.** Set $Z=\operatorname{Tr}_{\rm phys}L^N$ and $p_{\boldsymbol i}=\operatorname{Tr}_{\rm phys}(P_{\boldsymbol i}L^N)/Z$. One has

$$
      \|P_{\boldsymbol i}L^{1/2}\|_{2N}^{2N}
        =\operatorname{Tr}(P_{\boldsymbol i}LP_{\boldsymbol i})^N
        \le Zp_{\boldsymbol i} .                                      \tag{4}
$$

Diagonalize the positive compression on its range; scalar Jensen applied to each diagonal eigenvector's spectral measure for $L$ gives the inequality after summation. The adjoint has the same Schatten norm. For each mark insert (3) in the cyclic trace. Use (4) for all $2k$ half-steps and Schatten Hölder for the unmarked powers $L^t$, each contributing $Z^{t/N}$. All powers add to $N$ independently of whether consecutive marks touch. Division by $Z$ bounds the joint density term by the product of the norms in (3) and the factors $p_{\boldsymbol i}^{1/(2N)},p_{\boldsymbol j}^{1/(2N)}$ at its two sides, with an independent summation at each marked cut. No time gap of positive physical size is required.

For one bond write $p_i$ for its one-slice spin probability. The [high-spin bound (5)](critical_mass_physical_electric_local_variation.md) implies $p_i\le C\exp[-c i\log(i/\beta)]$ for all $i\ge C_K\beta^2$; its inverse-weight factor is at least one. On $b$ bonds, $p_{\boldsymbol i}\le\min_{a}p_{i_a}\le\prod_{a}p_{i_a}^{1/b}$ by inclusion of projection ranges and cubic invariance. For fixed $b$,

$$
  \sum_{i\;\mathrm{spin\ labels}}(2i+1)p_i^{1/(2bN)}
                              \le C_b(1+N)^4 .                         \tag{5}
$$

The sum up to $N^2$ has this bound even on dropping the probabilities. Beyond $N^2$, the upper tail gives $C e^{-c_b i/N}$ in the summand apart from its linear factor, whose complete sum is $O_b(N^2)$. Summing (3)–(4) costs at most $e^{C\beta q}[C_q(1+N)^4]^{2q}$. Since $\beta=4\log N/K$, this proves (1), in fact as a uniform upper on the absolute joint density against product Haar.

For the measure identification one may first project all the marked kinetic half-cuts onto finitely many spins. In the integral on rectangle tests these cutoffs tend strongly to the identity; all rectangle insertion kernels are bounded and the remaining transfers give trace convergence, or one may sum the absolutely convergent trace expansion just estimated. For clarity at a fixed cutoff $N>k$, at least one unmarked power $L^t$ is trace class and the remaining physical factors are bounded. The dominating sums in (5) then identify the resulting bounded density with the original measure on rectangles. Finite signed measure uniqueness extends the result to arbitrary joint spatial readouts. The one-slab theorem for measurements also containing actual [temporal links on a forest](critical_mass_physical_slab_forest.md) uses a different electric estimate.

**Physical time gaps and original neutral sources.** Suppose each cyclic gap of the distinct observed slices is at least $\tau N$, at fixed $\tau>0$. Then the joint density and its total variation are bounded by $C_{q,\tau,K}(1+\beta)^{C_q}$. To remove the exponential prefactor in (2), let $r_a=c/(1+i_a+\beta)$ at each bond. Convolution with normalized Haar on the group ball of radius $r_a$ is scalar on spin $i_a$. That scalar is at least $1/2$ by the character formula: on the ball each eigenphase of the spin matrix has magnitude at most $2i_a r_a$, so its normalized real trace is at least $\cos(2i_a r_a)$. The product convolution therefore recovers the vector's value at $x$ up to a scalar at least $2^{-b}$. For $y$ in these product balls the spatial Wilson action changes by at most $Cb\beta\max r_a\le Cb$ in its exponent. The original Fock multipliers at $x,y$ are comparable by $e^{Cb}$ from the fixed-rank Fock comparison through the cut model. Thus $V(x)\le e^{Cb}V(y)$ on the common remaining gauge–Fock space. Hold $V(x)^{1/2}$ fixed through the ball averages, apply Cauchy–Schwarz, and use the Haar volume lower $cr_a^3$. The resulting coefficient in (2) is at most $C^b\prod_a(1+i_a+\beta)^3$, uniformly in $x$. Take its two square roots in (3).

Split every intervening unmarked power $L^t$ into two equal powers $L^{t/2}$ adjacent to the neighboring projections. The finite-rank argument of (4), or the same compact compression argument, gives $\|L^{t/2}P_{\boldsymbol i}\|_{2N/t}\le (Zp_{\boldsymbol i})^{t/(2N)}$. The original half-steps can take their usual Schatten factors as before; split each projector as $P_{\boldsymbol i}^2$ to obtain both bounds when desired. Each block label now supplies a probability power at least $\tau/4$ for large $N$. Up to $C_K\beta^2$ the sums of the displayed polynomial evaluation factors are powers of $1+\beta$. The remaining sums are uniformly bounded by the original superexponential spin tail at this fixed positive probability power, including the $1/b$ loss for joint projections. This proves the improved estimate.

At any of the observed slices one may also insert a bounded original neutral one-slice source $O$ in its exact fiber representation, with the simultaneous coherent contacts kept together. Its resolved form is $K_{\rm el}^{1/2} V^{1/2} O\delta_x V^{1/2}K_{\rm el}^{1/2}$. Fiber Cauchy–Schwarz bounds each mixed block by $\|O\|$ times the corresponding diagonal forms of the source-free insertion, independently of its fermion parity. The factorization (3) acquires only $\|O\|$. At other slices the same factorization through $L^{1/2}$ applies without a spin projection. Thus (1) holds with the product of the exact source operator norms, and the physical-gap improvement holds when the marked half-cuts retain their stated neighboring unmarked stretches. Summing physical temporal smearings with the [original complete source bounds](full_time_restricted_sources.md) preserves the polynomial estimate for an arbitrary fixed number of such rows against every bounded joint test of the stated spatial links.
