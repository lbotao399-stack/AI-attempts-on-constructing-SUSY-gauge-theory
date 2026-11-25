# Two-sided probability bounds for the prescribed thermal singular pair

Let $\beta=4\log N/K$ at fixed $K>0$, and take the tori tiled by the regular even mesoboxes of the [signed subpole estimate](critical_mass_subpole_signed_chessboard.md). Fix a real mass sequence with $-\beta m_N\to b$, where $0<b<b_{\rm pole}$ and $b_{\rm pole}$ is the [one-loop Wilson coefficient](critical_mass_dirac_maxwell_edge.md). Let $\mathcal E_N$ denote the [prescribed-mass event](critical_mass_prescribed_pole_event.md) on which all sixteen real Pfaffians are positive and all scalar twists $z$ satisfy

$$
 (9+4\pi)/N\le s_{\min}(D_{m_N,z})\le(11+12\pi)/N.
$$

For every real seam $s$, let $\mathbb P_{\rm abs,s}$ denote the probability with density proportional to $e^{-\beta E}|P_{m_N,s}|$ on the original gauge links. Here $E$ is the unweighted Wilson plaquette action and $P_{m_N,s}$ the oriented Pfaffian. There are $c,C>0$ independent of $N,s$ such that for all sufficiently large $N$

$$
 \exp[-C(\log N)^9]\le \mathbb P_{\rm abs,s}(\mathcal E_N)
 \le \exp[-c(\log N)^2].                                      \tag{1}
$$

Both bounds also hold for the positive numerator on $\mathcal E_N$ divided by the original signed partition at the same seam. They hold for each probability with density proportional to the undivided degree-$2k$ complementary comass $F_k(m_N,s)$ at fixed $k$. The integer $k$ may also vary with $N$ provided $k\log\beta=o(\beta^2)$.

Choose $b<b'<b_{\rm pole}$. Eventually $m_N\in[-b'/\beta,0]$. By the signed subpole estimate a common gauge event has all real Pfaffians positive and their gaps at least $c_{b'}/\beta$. For each $s$ its complement costs at most $Ce^{-c\beta^2}$ in $\mathbb P_{\rm abs,s}$. Since the spectral upper on $\mathcal E_N$ is strictly smaller than $c_{b'}/\beta$, this proves its upper bound. The same estimate gives $1\le Z_{\rm abs,s}/Z_{m_N,s}\le1+Ce^{-c\beta^2}$, including at the periodic seam on these tori.

For the lower bound use one cube with internal link set of cardinality $n\le C(\log N)^8$ from the [logarithmic collar](critical_mass_local_pair_collar.md) at residual $N^{-2}$. Fix any exterior with an initial extension in the common good event. By the first crossing and twist bound of the prescribed-mass proof, the section of $\mathcal E_N$ contains a product of $n$ radius-$c/N$ balls about a configuration depending on that exterior. This assertion uses one reference-seam initial gap and the initial real signs. Subsequent gaps along the path follow at every twist by the $4\pi/N$ norm estimate.

For *every* choice of those ball centers the original conditional absolute law assigns this product probability at least

$$
 e^{-C\beta n}(c'/N)^{51n}.
$$

Indeed the [one-link Pfaffian interpolation](critical_mass_local_pair_probability.md) gives $(c'/N)^{51}$ per link on integrating $|P_{m_N,s}|$ in Haar measure. Iteration applies for the fixed exterior and the fixed centers. At most $6n$ plaquettes meet the selected links and each plaquette defect belongs to $[0,2]$, so reinstating the conditional Boltzmann factor costs at most $e^{12\beta n}$. Null conditional fibers carry zero marginal weight. The initial good set may be taken closed by using the signed theorem's nonzero gap and nonnegative real orientations. For example use the closed set on which all real singular gaps exceed or equal $c_{b'}/\beta$ and all real Pfaffians are nonnegative. Its projection is compact and has exterior probability at least $1-Ce^{-c\beta^2}$. Integrating the conditional lower on this projection proves (1). No choice of centers is integrated. The positivity of every real orientation on $\mathcal E_N$ and the partition comparison prove the signed claim.

Finally the operator norm of the massive Wilson matrix is at most 9 for all sufficiently large $N$. The paired singular product gives $F_k\ge9^{-k}|P_{m_N,s}|$ everywhere, including singular fields. The signed subpole estimate bounds the integral of $F_k$ over the full torus by $(C\beta)^k(1+Ce^{-c\beta^2})Z_{m_N,s}$ and over the bad set by $(C\beta)^k Ce^{-c\beta^2}Z_{m_N,s}$. Dividing each estimate by the corresponding bound on the full $F_k$ integral proves the upper and lower in (1), with respective multiplicative losses at most $(C'\beta)^k$. Their logarithms are $o(\beta^2)$ on the stated range. Thus the event is rarer than every inverse power of $N$ in the strict band, even though its cost per four-volume vanishes. The lower bound at $b=b_{\rm pole}$ from the prescribed-mass proof retains its volume-rate scope.
