# A lower bound for all six clovers on the marked time sheets

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator; OpenAI Codex, calculation from `a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14`. Let $\nu$ be the positive physical vacuum at $m=1/2592$, $3\mid N$, $\beta=4\log N/K$, $K>0$ fixed. At a nonempty deterministic set $S$ of fine sites form the real six-by-six matrix
$$
 H_S(P,Q)=\frac{\beta}{|S|}\sum_{x\in S}F_P(x)\cdot F_Q(x),
$$
where $P,Q$ label the six ordered coordinate planes and $F_P(x)$ is the complete original three-color clover based at $x$. At fixed mass there are constants $b_m,c_m,C_m>0$ independent of the set and volume such that eventually
$$
 \Pr_\nu\{\lambda_{\min}(H_S)\le b_m\}
 \le C_m(1+\beta)^3 e^{-c_m|S|}.                                     \tag{1}
$$
In particular all $N$ time sheets, including the source and the two centered sinks, have simultaneous lower bound $b_m I_6$ except with probability at most $C_m N(1+\beta)^3 e^{-c_mN^3}$. This removes the [time-folded fields](reflected_time_price_obstruction.md) with an estimate on their physical probability. The matrix here is the local equal-site color contraction averaged over a set; the original separated Ward products also contain the valence propagator.

**A single tagged spatial bond.** Fix a real unit coefficient vector $v$ in the six planes. Choose $(\mu,\nu)$, $\mu<\nu$, with $|v_{\mu\nu}|\ge1/\sqrt6$, with time labeled zero. At each tested root $x$ take as target the positive $\nu$-link based at $x+e_\mu$. In the plaquette path $(+\mu,+\nu,-\mu,-\nu)$ this is the second step. The other three cyclic orders at $x$ use their parallel $\nu$-links at $x$, $x-e_\nu$, $x-e_\mu$, $x-e_\mu-e_\nu$ or $x+e_\mu-e_\nu$; when the first leaf's other three steps are also included none duplicates the target. A different plane with a $\nu$-edge cannot reach the offset $+e_\mu$ unless its other axis is $\mu$. Thus among the 24 rooted leaves only the first leaf in this plane uses the target. The link is spatial even for an electric target plane. In the source quaternion convention each leaf contributes one half of its three-vector. [Original curvature array](../ward_ensemble/wilson_gauge.py) · [Exact incidence replay](check_six_clover_sheet.py)

Partition $S$ by the four coordinate residues modulo three. Retain a largest class of $k\ge |S|/81$ sites (on a single time sheet $k\ge|S|/27$). Their periodic maximum separations are at least three in at least one coordinate. Every rooted leaf lies within maximum distance one of its root. Hence no other retained row or tagged face depends on this target bond. Write $U_P$ for the first rooted face on the chosen plane and $Y_P=\beta(1-\operatorname{tr}_{\mathbf2}U_P/2)$ for its price. With all other links fixed, $U_P$ is a fixed left and right translate of the varied link.

At fixed exterior the physical conditional density of the varied link, relative to Haar probability, is bounded by $C_m(1+\beta)^{3/2}$. The Wilson conditional weight is a single exponential of half trace at stiffness at most $6\beta$, and the positive massive Pfaffian has log oscillation at most $C_m$ on this link by its fixed-rank derivative. [One-link upper density](positive_mass_plaquette_masks_review.md) In unit-quaternion coordinates the Haar image under the imaginary three-vector has density $1/(\pi^2\sqrt{1-|w|^2})$ on $|w|<1$; the two hemispheres each contribute surface Jacobian $1/\sqrt{1-|w|^2}$ divided by the three-sphere area $2\pi^2$. When $|\operatorname{tr}_{\mathbf2}U_P/2|\ge1/2$ this density is at most $2/\pi^2$. The condition
$$
 \sqrt\beta\left|\sum_Q v_Q F_Q(x)\right|\le\epsilon
$$
forces the varied imaginary three-vector into a ball of radius $2\sqrt6\epsilon/\sqrt\beta$, with center fixed by the exterior. Thus the conditional probability of the displayed condition together with the stated trace cap is at most $C'_m\epsilon^3$ on every exterior, eventually. No sum of inverse singular values at the equator occurs in this estimate.

**Counting small rows and the excluded caps.** Fix $0<\epsilon<1$ so $C'_m\epsilon^3\le2^{-8}$. For any specified subset of the $k$ selected sites, repeatedly condition on each target bond. The capped small-row events for the other selected roots involve no such bond, so their joint probability is at most $2^{-8}$ to the power of the subset size, even though the physical conditional densities are correlated. A union bound gives probability at most $2^{-3k}$ of at least $k/2$ capped small rows. On failure of the trace cap one has $Y_P>\beta/2$. The $k$ tagged faces are distinct with the same orientation, and the [physical fixed-tilt mask estimate](positive_mass_magnetic_divergence.md) gives
$$
 \Pr_\nu\{\#\text{ cap failures}>k/4\}
 \le \exp[-\beta k/16+C_mk+C_mN^3e^{-MN}],\qquad M=\log(1+m).
$$
Indeed the sum of their prices then exceeds $\beta k/8$. If $v^T H_S v\le\epsilon^2/(8\cdot81)$, at most $k/8$ selected sites can violate the small-row condition, by summing their squared norms. Outside the cap failure event this leaves at least $k/2$ capped small rows. Combining the two estimates gives an upper bound $C_m e^{-c k}$ for each fixed unit direction.

The pointwise bound $|F_Q|\le2$ gives $v^T H_S v\le24\beta$ for every real unit $v$. Put $b_m=\epsilon^2/(32\cdot81)$. A net of the unit sphere in $\mathbb R^6$ of radius $\sqrt{b_m/(24\beta)}$ has at most $C_m(1+\beta)^3$ elements by disjoint Euclidean ball packing. If the least eigenvalue is at most $b_m$, the triangle inequality in the scaled sheet norm gives a net direction with squared norm at most $4b_m$. Applying the last fixed-direction estimate on the net proves (1). Since the matrix is real symmetric, the same lower matrix inequality holds on complex plane coefficients.

**Cost in the physical fit.** Impose (1) on polynomially many deterministic sets, including all full time sheets, in each of the two original histories. Let $k_0$ be the least cardinality. For the normalized fitting numerator or determinant at $t=N/3$, divide the error from imposing these lower bounds by $\lambda_{\rm cut}^2$, where $\lambda_{\rm cut}$ is the smaller unrestricted least spin-plane eigenvalue at $t$. For $\ell=\lfloor\beta^p\rfloor$, $0<p<1/72$, its log is bounded above by
$$
 -c_m k_0+(2\log160)t/\ell+O_m(\log N).
$$
Use (1) in the [point-source supremum and positive-vacuum conditioning bound](positive_mass_plaquette_masks.md). At the temporal and spatial prescriptions of [the October graph estimate](observed_physical_plaquette_masks.md), add $\max_{j=1,2}[2 z_j r_j+19440(1+z_j)^3]$, where $z_j$ is the last stiffness and $r_j$ the projected spatial cycle rank. This covers the two actual observed vacua whenever the two error probabilities tend to zero. In particular for complete marked time sheets at $z_j=O(\beta)$, any spatial forest and any depth leave an upper log rate $-c_m$ at speed $N^3$. The retained floor gives no lower bound on the sign of contraction between separated sheets.
