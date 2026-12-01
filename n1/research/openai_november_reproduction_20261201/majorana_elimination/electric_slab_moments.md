# All fixed moments of the physical spatial mean of electric energy

Li Botao, human operator. OpenAI Codex, calculation. [Issue 107][issue], original Wilson–Majorana B08/C14, input [170f7f53][input]. On the original $N^4$ thermal torus take $3\mid N$, $N\ge36$, $\beta=4\log N$, $|m|\le1/2592$. Write $L=3N^3$ for the number of spatial links per time slice. A bar denotes the arithmetic mean over these links, or over all spatial translates of the indicated oriented link when its direction is specified.

The November QCD [replicated insertion bound][tiles] requires the actual seam, reflection-copy hypotheses, link-plane positivity and homogeneous source parity. The November chiral [buffered test][chiral] uses normalized linear evaluation and positivity of reflected even marks. We use the positive *temporal* transfer of the Majorana theory in its electric frame, $T=K_\beta^{1/2} A K_\beta^{1/2}$ on the original invariant space. Here $A$ includes the full spatial Wilson and Fock weights. Repeating a projection on the thermal time slices admits the direct trace estimate below. It preserves the original Gauss constraint, including nonsinglet occupations, and the signed vacuum $Z=\operatorname{Tr}T^N$.

The [endpoint pressure argument](endpoint_maxwell_ward.md) supplies the Maxwell law and the unbounded one-link input for every mass sequence on the cap, including both constant endpoints. The arguments below first establish the result with their original vanishing-mass inputs.

## A tail bound for a whole slice

The link spin $j$ and its dimension $d=2j+1$ are measured by the commuting spectral projections of all link Casimirs $C_e=j_e(j_e+1)$. Let $\omega$ denote the state $T^N/Z$ and put $\psi(d)=\min(d^2/\beta,d)$. The one-link eigenvalue is $\lambda_d(b)=2e^{-b}I_d(b)/b$. The [original Bessel comparison][pressure], equations (5)–(6), gives absolute positive constants $c,C$ with
$$
 \log\frac{\lambda_d(2\beta)}{\lambda_d(\beta)}
 \ge\beta\big(\sqrt{1+[d/(2\beta)]^2}-1\big)-\tfrac52\log2
 \ge c\psi(d)-C .
$$
For the projection $P$ on $\overline\psi>u$, Schatten Hölder applied to $T^{1/2}PT^{1/2}$ and $T^{N-1}$ yields
$$
 \omega(P)\le[\operatorname{Tr}((PTP)^N)/Z]^{1/N}.
$$
Indeed $PTP$ and $T^{1/2}PT^{1/2}$ have the same nonzero eigenvalues. On the event, $P K_\beta P\preceq e^{-L(cu-C)}K_{2\beta}$. The nonzero spectrum of $PTP$ equals that of $A^{1/2}P K_\beta P A^{1/2}$, since $K_\beta,P$ commute. Congruence and eigenvalue min–max give the upper trace ratio with temporal stiffness $2\beta$. The signed/pure pressure comparison in [equation (1)][pressure] costs $e^{CNL}$ across the two partitions; the corresponding pure ratio is at most one by the positive Wilson plaquette integral. Thus, uniformly on the full mass interval,
$$
 \Pr(\overline\psi>u)\le\min(1,e^{-L(cu-C')}).
 \tag{1}
$$
Every fixed moment of $\overline\psi$ is bounded.

## Recovering the quadratic high-spin tail before taking moments

For an integer $J\ge A_0\beta$, join high links ($j_e>J$) at common endpoints. For a connected component $S$ write $s=|S|$ and $H_S=\sum_{e\in S}(j_e-J)$. The [component comparison][clip], equations (2)–(4), cuts the links incident to $S$ in the spatial Fock and Wilson factors, with a cost $e^{C\beta s}$. At each vertex it keeps its actual Fock spin and the exterior boundary labels and caps the high spins at $J$ or $J+1/2$ according to parity. On the entire cap the occupation matrix stays between $1+m$ and $7+m$. These finite-volume comparisons give for a specified component, its high labels and low boundary,
$$
 \Pr(S,\{j_e\}_{e\in S})\le
 \exp\left[C\beta s+C\sum_{e\in S}\log(2+j_e)
        -\theta_J(H_S-s/2)\right],\qquad \theta_J=2\log(4J/\beta).
 \tag{2}
$$
In particular (2) is uniform also at the fixed lower endpoint. The [fixed-mass pressure review][fixed] gives the same domain. The argument below estimates the random spatial average before raising it to a power.

Fix $p\ge1$ and $M>2$. Call a component exceptional when
$H_S/s>D[\beta+\log(2+J)]/\theta_J$. Take $A_0,D$ large, depending only on $p,M$. On this event (2) is at most $e^{-[pM\log(2+J)+C_1]s-\theta_J H_S/4}$. This follows by absorbing $C H_S/(2+J)$ after bounding each logarithm by $\log(2+J)+(j_e-J)/(2+J)$. The fixed $C_1$ may be made as large as required. Let $X_J$ be $L^{-1}$ times the sum of $H_S$ on the exceptional components. For each root edge assign it $H_S/s$ on its exceptional component and zero otherwise. Jensen over roots bounds $\mathbb E X_J^p$ by the mean of their $p$th moments. There are at most $C_2^s$ connected shapes containing a given edge. In the sum over half-integer excesses the factor $(H_S/s)^p$ costs at most $C_p e^{\theta_J H_S/8}$ since $\theta_J$ is bounded away from zero. The remaining independent geometric sums cost $C_3^s$. Choosing $C_1>\log(C_2 C_3)+1$ gives
$$
 \|X_J\|_{L^p(\omega)}\le C_{p,M}(2+J)^{-M},\qquad
 \overline{(j-J)_+}\le C_{p,M}\beta\,\overline{{\bf1}_{j>J}}+X_J .
 \tag{3}
$$
The latter inequality holds on each configuration of *representation labels*. It uses $[\beta+\log(2+J)]/\theta_J\le C\beta$ for $J\ge A_0\beta$.

Set $J_0=\lceil A_0\beta\rceil$. If $j\ge2J_0$, integration of $(j-y)_+$ on $[J_0,\infty)$ gives $j^2\le8\sum_{J\ge J_0}(j-J)_+$. Below $2J_0$, $j^2/\beta\le C_{A_0}\psi(d)$. Sum (3) on each configuration, using $\sum_{J\ge J_0}{\bf1}_{j>J}\le (j+1){\bf1}_{j>J_0}\le C\psi(d)$. Taking the $L^p$ norm only at the end, (1), (3) and the summability of the exceptional norms give
$$
 \boxed{\quad\sup_{N,\ |m|\le1/2592}
       \left\|\overline{C_e/\beta}\right\|_{L^p(\omega)}<\infty
       \quad(1\le p<\infty).\quad} \tag{4}
$$
Each separate direction costs at most three times the all-link mean. Reversal preserves the link Casimir. The corresponding spatial-gauge statement also holds for the empirical mean of $\beta(1-q_P)$ over a spatial face orientation, with $q_P=\operatorname{tr}_{\bf 2}U_P/2$ in the spatial slice frame. Indeed, project onto an event of large total spatial defect there and repeat the compressed trace estimate. Spatial Wilson weights are multipliers, and on the event the original weight is bounded by the half-spatial-stiffness weight times the exponential of minus half the event threshold. Use the signed/pure comparison and the [tree lower and open-chain upper pressure bounds][pressure], equation (2), at the two spatial stiffnesses with unchanged temporal stiffness. On $\beta=4\log N$ their per-site log ratio is bounded. This gives the analogue of (1) and all fixed spatial moments. The two frame statements use their respective thermal probability laws.

## Concentration on the actual vanishing-mass trajectory

Assume in addition $m_N\to0$. In one fixed direction, the [finite-set electric law][law] gives joint limits $d_e^2/\beta\Rightarrow |H_e|^2$, where the three independent real Gaussian colors have covariance $Q=I-\Pi$, and $\Pi$ is the exact-curl orthogonal projection on four-dimensional lattice faces. The diagonal of $Q$ is $1/2$. The [untruncated one-bond theorem][clip] supplies uniform integrability of $d_e^2/\beta$ at this mass sequence.

Use $M$ distinct parallel links in a spatial cube of fixed side. Their limiting block mean has expectation $3/2$ and variance
$$
 \frac{6}{M^2}\operatorname{Tr}(Q_M^2)\le\frac{3}{M},
$$
where $0\preceq Q_M\preceq I$ is the compression to those faces, of trace $M/2$. One-bond uniform integrability suffices for convergence of the first absolute deviation of this fixed block. The mean of its spatial translates on the torus is exactly the full direction mean. Jensen gives an upper limit $\sqrt{3/M}$ for the absolute deviation of the latter. Send the fixed cube size to infinity, then use (4) and interpolation to obtain
$$
 \boxed{\quad \overline{C_e/\beta}\longrightarrow 3/8
              \quad\text{in every fixed }L^p(\omega).\quad} \tag{5}
$$
There is no assumption on correlations at offsets growing with $N$. For any bounded continuous function of finitely many scaled labels, the same translated average converges in every fixed $L^p$ to its Maxwell expectation. Indeed correlations of two widely separated copies of the limiting Gaussian vector tend to zero because each row of the projection is square summable. Bounded continuous tests then decorrelate by convergence to independent Gaussian vectors, so the limiting cube variance tends to zero. Tests with discontinuities of limiting probability zero also work by bounded approximation. For continuous tests bounded by a constant times $1+d_e^2/\beta$, truncate first: the mean tail has vanishing $L^1$ by one-bond uniform integrability and bounded higher moments by (4), hence vanishing fixed $L^p$ after interpolation. This last claim concerns the spatially averaged tail.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/170f7f53841be2112610b9531ea6ccc36dc5b582
[tiles]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Chess.lean#L210-L239
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L70
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
[clip]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md
[fixed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[law]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_representation_law.md
