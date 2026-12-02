# The first required cutoff excludes all sufficiently weak common couplings

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107][issue], input [2884479e][input]. Use the November [same-vacuum mass calibration][nov] with the original four-leaf currents, both spin projections, the signed thermal partition and $t=N/3$. Write $\mathfrak m_N$ for the measured Ward mass, the ratio of the original numerator $P$ to the original denominator $\widehat\delta$. The allowed bare mass is $|m|\le1/2592$. In the running family $g^2=K/\log N$, $K$ is the common positive coupling parameter.

There exists $K_*>0$ such that for every $0<K<K_*$ the following statements hold for the **original compact signed theory**:

- At $N=36$ the denominator and numerator are strictly positive throughout the bare mass cap, and $\mathfrak m_{36}>119/10^6$ throughout that cap.
- At $N=39,42,45$ each denominator is strictly positive throughout the cap and each Ward mass has exactly one simple zero. Its bare mass obeys the following strict bounds.

| Period | Lower bound on $10^9m$ | Upper bound on $10^9m$ |
|---:|---:|---:|
| 39 | $-360841$ | $-360839$ |
| 42 | $-265250$ | $-265247$ |
| 45 | $-199450$ | $-199447$ |

The threshold exists for these four fixed periods simultaneously. Its numerical value is undetermined. In particular a choice of arbitrarily weak common coupling cannot give the negative signal demanded at the first cutoff, even if the lower bare mass is allowed to vary within the cap.

## Compact leading amplitudes

At fixed $N$ the full compact Laplace theorem gives convergence in $C^1(m)$ on this cap of each original two-clover amplitude divided by $g^2$, including its centered-time differences. Its leading covariance consists of the ordinary nonconstant Maxwell modes **and** the constant commutator of the flat holonomies. For each color and each plane the latter contributes $1/(3N^4)$ in these coupling-divided units. After the spatial and color sums the separated electric and magnetic zero-mode covariances are $-2/N$ and $1/N$, respectively, before electric reflection. The nonconstant terms are identical to those in the [thermal Fourier calculation](finite_thermal_negative_ward.md). [Compact theorem and zero mode][compact] · [Uniform compact expansion][log]

For clarity, use the existing checker's two temporal-spin rows. Each stores the full squared spin norm, its centered derivative, and the derivative of its electric–full mixed reading. At zero spatial momentum put $a=1+m$. In the periodic Maxwell calculation the two electric arcs contribute
$$
 V_+=\frac{3a^{t-1}}{N(1+a^N)},\qquad
 V_-=\frac{3a^{N-t-1}}{N(1+a^N)} .
$$
A common spatial factor is omitted from every row as in the source checker. In the complete compact calculation the electric part in spin $\sigma$ becomes $2 V_\sigma/3$, and the magnetic part becomes $V_{-\sigma}/3$. Indeed the temporal zero-mode gluino projector exchanges the two electric spin weights when its bivector is changed to magnetic. The harmonic covariance has no electric–magnetic entry. Use the sum of the two parts for the full spin norm and retain only the electric part for its mixed reading. The centered derivatives and bare-mass derivatives follow by differentiating these same finite powers. In particular the formulas remain regular at $m=0$.

Let $p_+,p_-$ be the two leading full squared spin norms. The native spin determinant expresses the ratio using exactly those rows. Directed interval arithmetic on the complete mass interval gives, at each of the four periods,
$$
 \frac{\widehat\delta^{(0)}}{2p_+p_-}>18/100,\qquad
 \frac{\partial_m P^{(0)}}{2p_+p_-}>17/100,\qquad
 \partial_m\mathfrak m_N^{(0)}>1/2 .
$$
The superscript denotes the fixed-period weak-coupling limit after the common coupling factors are removed. The two $p_\sigma$ are enclosed strictly above zero on the full interval. The derivative in the middle is taken before dividing by their product. For the ratio derivative the computation differentiates the denominator as well. The enclosures for the leading Ward ratio at $m=-1/2592$ are

| Period | Lower bound on $10^{12}\mathfrak m_N^{(0)}$ | Upper bound on $10^{12}\mathfrak m_N^{(0)}$ |
|---:|---:|---:|
| 36 | $119536912$ | $119536913$ |
| 39 | $-25175538$ | $-25175537$ |
| 42 | $-121447230$ | $-121447229$ |
| 45 | $-187564774$ | $-187564773$ |

At each upper endpoint the ratio is positive. The [interval replay](check_fixed_period_compact_ward_sign.py) also encloses opposite numerator signs at the quoted root brackets. It sums the entire finite spatial momentum grid using permutations and sign multiplicities. The common positive factors cancel only after summing all modes and thermal arcs.

## Transfer back to the actual integral

At fixed period the scaled actual denominator converges uniformly to one bounded strictly above zero on the compact mass interval. The quotients therefore converge in $C^1$. The positive derivative bound persists with a smaller strict margin. At $N=36$ the limiting lower-endpoint value is greater than $119/10^6$, so the same lower bound holds on the whole cap for sufficiently small positive coupling. At the other three periods the actual signs at the two interior mass brackets persist. Continuity and the strictly positive derivative give existence, uniqueness and simplicity. Taking the minimum of the four positive coupling thresholds in $K=g^2\log N$ gives the claimed common interval. The argument keeps all compact link configurations and the original Pfaffian orientation through the donor limit.

At the first lower endpoint there is also a quantitative constraint on a candidate finite-coupling construction. In positive, negative spin order form the real two-row matrix of the two centered derivative readings, each divided by its own full squared spin norm as in the [thermal comparison](finite_thermal_critical_mass.md). The compact limiting matrix has determinant in $(30953,30954)/10^9$ and Frobenius norm in $(407220589,407220590)/10^9$. Its least singular value exceeds $19/250000$. Any actual matrix with a strictly negative determinant must differ from this compact matrix in operator norm by more than $19/250000$, since the line segment crosses a singular matrix. Whether a common finite $K$ produces that correction and the required signs at every cutoff remains open.

This gives a test in terms of the original action response. Hold $N=36$ and $m=-1/2592$ fixed and differentiate in the Wilson stiffness $\beta$. For each entry of the spin matrix let $p_R$ be its undivided derivative-row polynomial and $p_Q$ its undivided full-norm row polynomial, including all finite spatial sums. Their signed gauge integrals against $e^{-\beta E}dU$ will be denoted by $I_R,I_Q$. Write $I_{ER},I_{EQ}$ for the same integrals with one insertion of the original Wilson plaquette energy $E$. The finite-volume source polynomials in bare units do not depend on $\beta$, so the derivative of each matrix entry is exactly
$$
 \frac{d}{d\beta}\frac{I_R}{I_Q}
   =-\frac{I_{ER}}{I_Q}+\frac{I_R I_{EQ}}{I_Q^2}.
$$
Either energy insertion may be centered by the **same** constant at each stiffness. Along an interval on which both row denominators are nonzero, integrate these four responses from the candidate stiffness to a finite upper stiffness and then take the latter to infinity. The compact theorem supplies the boundary matrix. If the candidate has negative determinant, at least one of the four integrated responses has absolute value greater than $19/500000$, since a two-by-two matrix has operator norm at most twice its largest absolute entry. This is an improper integral of the actual response with its sign; the limit exists by the two boundary matrices. It is a necessary test at one specified cutoff and mass.

[First logarithmic response at this endpoint and its critical-window limit](holonomy_ward_response.md).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2884479e96bbbca2c66eced24fe7853116d2fd2a
[nov]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#1-the-limiting-covariance-of-two-clovers-at-fixed-period
[log]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
