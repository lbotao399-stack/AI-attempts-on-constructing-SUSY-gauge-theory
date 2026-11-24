# An explicit separation range for the signed singlet axial Ward zero

Keep the physical logarithmic coupling, compact interval $|m|\le1/2592$ and the original observable (1) of the [point-split axial theorem](signed_singlet_axial_ward_zero.md). The common radius there can be taken to be
$$
 L_N=\left\lfloor\exp[(\log\beta)^{2/3}]\right\rfloor,\qquad
 \beta=4\log N/K.
$$
In fact, at any spatial separation $2\le R\le\sqrt N$ the numerator and denominator correlators each differ from the infinite flat Wilson correlator at the **same bare mass** by at most
$$
 C\exp[-c\log\beta/\log\log\beta]+C(1+R)/N                         \tag{1}
$$
for some $c,C>0$ and all sufficiently large $N$. This also permits any fixed power of $R$ multiplying the error on the displayed common radius.

**Uniform high moments to logarithmic order.** Let $j$ be the spin of a specified spatial link in the positive electric state, $d=2j+1$. In the [electric component-clipping proof](signed_electric_casimir_tail.md) the constants in (3) and the number of anchored shapes of size $s$ are independent of the desired moment order. For $J\ge A_0\beta$ integer put $\theta_J=2\log(4J/\beta)$ and retain the same total component excess $H_S$. Equation (3) there bounds the event weight by
$$
 \exp\{C[\beta+\log(2+J)]s-\theta_J H_S/2\}
$$
after enlarging $A_0$. In splitting good and exceptional components choose the threshold
$$
 H_S>D[\beta+(M+1)\log(2+J)]s/\theta_J
$$
with one numerical $D$. On exceptional components the weight is at most $\exp[-(\beta+M\log(2+J)+C_1)s-\theta_JH_S/4]$. Taking $C_1$ to absorb the fixed geometric bounds on shapes and half-integer excess sums gives a total excess per marked edge at most $C e^{-\beta}(2+J)^{-M}$. On the complementary components their total excess is at most the threshold per high edge times their total size. For $4\le M\le 2\log\beta$ and every $J\ge A_0\beta$, the threshold per edge is at most $C\beta$ independently of $M$: $\log(2+J)\le C+\log\beta+\log(J/\beta)$ and $(\log\beta)^2\le C\beta$. Thus
$$
 \mathbb E(j-J)_+\le C\beta\Pr(j>J)+C e^{-\beta}(2+J)^{-M}.          \tag{2}
$$

Set $J_0=\lceil A_0\beta\rceil$, $Y=(j-J_0)_+$. From the [uniform pressure spectral inequality (6)](physical_running_pressure.md), $\mathbb E Y\le C$ and $\Pr(d>H)\le C\beta/H^2+C/\beta$ for $\sqrt\beta\le H\le\beta$. At $J=J_0+\lceil u\rceil$ the recurrence implies
$$
 \mathbb E(Y-u-1)_+\le C\beta\Pr(Y>u)+C e^{-\beta}(2+J_0+u)^{-M}.
$$
Integrate with $p(p-1) u^{p-2}\,du$ for integers $2\le p\le\log\beta$ using $M=p+3$. This bounds $\mathbb E(Y-1)_+^p$ by $Cp\beta\mathbb E Y^{p-1}+C p^2$, since the remaining integral is bounded by one upon splitting at $u=1$. For $Y\ge2p$, $Y^p\le e(Y-1)^p$. On the complement $Y^p\le(2p)^p$. Induction and the bounded first moment give
$$
   \mathbb E(1+d/\beta)^p\le(Cp)^{Cp},\qquad 1\le p\le\log\beta .     \tag{3}
$$
The finite-volume kinetic eigenvalues give all moments before integrating. Bounds (2)–(3) use positivity only in the electric slice representation of the full signed theory.

**Moving the original spectator by one step.** As in the point-split theorem, the temporal sink edge is first collapsed exactly to one of its two endpoints. Any remaining one-step comparison has the original on-site $P(0)$ and one neutral, uniformly bounded recipient word. Write $F$ for the original canonical Fock multiplication, $A^2=vF$ for the full spatial multiplier, $K_\beta$ for the electric convolution, $T=A K_\beta A$. The [multitime commutator identity (2)](signed_multitime_gluino_singlets.md) moves the spectator through this one step. It requires $B=F^{1/2}O F^{-1/2}$ or its reversed conjugation $F^{-1/2}O F^{1/2}$, where $O$ is the coherent insertion of $P$. The outer error is next to the empty thermal interval of length $N-1$. The relative insertion is $K_\beta^{-1/2}[K_\beta,B]K_\beta^{-1/2}$ with its sign depending on the orientation. The thermal trace error is bounded by the square root of its electric input or output second moment times the norm of the recipient.

The charge matrix times $\gamma_5$ is block diagonal in the temporal transfer basis. Thus the original spectator has two annihilation rows or two creation rows. By the [exact one-body conjugation (3)](signed_gluino_temporal_star.md) the rows of $B$ are either bare, or are a bounded sum of a row with coefficient $B_m^{-1}$ and a row with the finite nearest-neighbor pair shear applied to that coefficient. Here $B_m=(4+m)I-\tfrac12\sum_{i\;\mathrm{spatial\ axes}}(T_i+T_i^*)$ is the spatial occupation matrix. The same statement for the reversed move follows by taking adjoints. Its inverse has the convergent Neumann series in those six adjoint shifts, with absolute path weights of length $k$ summing to $(4+m)^{-1}[3/(4+m)]^k$. Truncate at length $h$ on each of two rows and write $\rho=3/(4-1/2592)<1$. The error is $C\rho^h$ in row norm. Also after conjugation of the approximants and the exact rows by $F^{1/2}$ or $F^{-1/2}$ their difference costs $C\rho^h$, since the corresponding one-particle matrices are uniformly bounded. Thus, in the two original bounded thermal terms of the commutator identity, the truncation costs $C\rho^h$ **before** using any inverse electric multiplier.

Each retained contracted word uses at most $n=2h+2$ spatial link occurrences. A single term with fixed paths has bounded multiplication norm independent of their length: each adjoint path is unitary on its three colors, with finitely many bounded canonical endpoint rows and shear spin coefficients. One may expand all path entries into single-link components instead at a total absolute coefficient cost $C^n$. The two Neumann expansions give a uniformly bounded sum of absolute scalar weights. On the participating bonds decompose each term as a sum of its joint spin shifts. There are at most $3^n$ shifts since a link occurrence tensors spin with one. Each shift piece has norm at most the original term norm by orthogonality. The relative commutator on an input sector multiplies that shift piece by $e^u-e^{-u}$, $2u$ the log ratio of products of the electric eigenvalues after and before the shift. The [adjacent Bessel inequalities (5)](physical_running_pressure.md) give
$$
 |u|\le C n\operatorname{arsinh}\big((d_{\max}+2n+2)/\beta\big),
$$
where $d_{\max}$ is the largest dimension on the marked bonds. On $d_{\max}\le\beta^{3/4}$ this bounds the absolute multiplier by $C n\beta^{-1/4}$ if $n\le\log\beta$. On the complementary event its square is bounded by $[C(1+d_{\max}/\beta)]^{C n}$. This event has probability $\le C n\beta^{-1/2}$ by the one-bond bound above. Cauchy–Schwarz, (3) and bounding a maximum power by the sum over at most $n$ bonds bound the electric mean of the squared multiplier on this event by
$$
    \beta^{-1/4}\exp[C' n\log(2+n)]
$$
whenever the required moment $2C n$ is at most $\log\beta$. Orthogonality of output sectors within each shift makes this an upper bound times the squared term norm even for electric states with sector coherences. The adjoint estimate uses the output labels as inputs and obeys the same bound. Summing the shifts, paths and finite spin-color contractions increases the square-root errors by at most $C^n$. Choose $h=\lfloor\epsilon\log\beta/\log\log\beta\rfloor$ with $\epsilon>0$ sufficiently small in these numerical bounds. Including the low-input terms, the thermal commutator error for the truncated polynomial is $O(\beta^{-1/16})$. The longer paths already cost $C\rho^h$. Together these give the first scale in (1).

**Equal-time comparison at the same mass.** The resulting collapsed word contains a fixed number of canonical site rows transformed by fixed powers of the one-particle Fock conjugation, and for a spatial sink edge a single adjoint link. This word uses the original full $F$, since the truncation was needed only to bound the commutator. In the [quantitative equal-time estimate](quantitative_signed_slice_hierarchy.md) compare to the flat theory at the actual mass $m$. The [uniform pressure bound](fixed_negative_mass_pressure_review.md) gives an excitation energy density $O(\beta^{-1/5}+N^{-1})$ by the same norm tilt and entropy upper bound there. In the translated box frames the trace-norm distance per site between the actual and same-mass flat $S$ matrices, and between their fixed real powers, is $O(\beta^{-1/4})$: use the bond estimate (3) of the quantitative equal-time proof with box side $\lceil g^{-1/2}\rceil$ and telescope the one-particle factors. Replacing actual site row conjugations by the flat conjugations then costs $O(\beta^{-1/8})$ by the squared row bound. The paths in each color contraction use at most one bond, hence cost $O(\beta^{-1/4})$ independently of the distance between the two neutral insertions.

The same-mass flat excitation energy obeys $E_m(p)\ge c|p|$ near spatial momentum zero and is bounded below off it, uniformly on the mass interval. Indeed the [energy formula](three_gluino_transfer_spectrum.md) gives $\cosh E_m-1=[(B_m(p)-1)^2+\sum_i\sin^2p_i]/(2B_m(p))$, with $B_m(p)$ in a compact positive interval and with the Wilson term nonzero at every nonzero corner where all the sines vanish. The number of energies below $t$, divided by spatial volume, is bounded by $C(t+N^{-1})^3$. The occupation split at $t=(\beta^{-1/5}+N^{-1})^{1/4}$ and the projected-row Cauchy–Schwarz bound of the equal-time proof give error $C(\beta^{-1/5}+N^{-1})^{3/8}$. The limiting projectors at $p\ne0$ have first derivatives $O(1/|p|)$ uniformly in the bare mass: differentiating the spectral projection of the bounded analytic Hermitian matrix costs at most its uniform symbol derivative divided by its gap $2\sinh E_m$. The flat coherent factors have bounded derivatives. The momentum Riemann sums therefore cost $C(1+R)/N$ as in the same proof. These estimates also cover the purely spatial current and the denominator without any time commutation. The three power errors are absorbed by (1). Formula (3) and the separated free Wilson insertion of the point-split theorem now give its endpoint signs, nonzero denominators and finite signed roots on this explicit range.
