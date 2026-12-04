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

## Exactly one physical zero on the entire mass cap at large fixed period

For every sufficiently large $N$ divisible by three there is $g_N^*>0$ such that, throughout $0<g<g_N^*$, the original full-probe denominator is strictly positive at **every** $|m|\le1/2592$ and the physical Ward ratio has exactly one zero on this whole interval. The zero is simple. For any fixed $M$ larger than the full-probe coefficient $\beta_\chi$ in the [compact central-window theorem, (2)][compact], it lies in $(-M/N^4,0)$ after reducing $g_N^*$ and increasing the initial period if necessary.

First take the compact ordered coefficients at fixed $N$. For $m\ne0$ put $S=\sinh|\log(1+m)|$. At zero spatial momentum let $J$ be the electric-selected spin, positive for $m<0$ and negative for $m>0$. In the source units of the zero-mode calculation above, the two periodic electric readings are $V_J$ and $V_{-J}=V_J e^{-(N-2t)|\log(1+m)|}$. Their centered derivatives are $-S V_J$ and $S V_{-J}$. The compact zero-mode full norms, ordered as $J,-J$, and the two electric–full marks are
$$
 \left(\frac{2V_J+V_{-J}}3,\frac{V_J+2V_{-J}}3\right),
 \qquad
 \left(\frac{2V_J}3,\frac{2V_{-J}}3\right).
$$
Thus the zero-mode errors $-\partial p_\sigma-Sp_\sigma$ are $-2SV_{-J}/3,-4SV_{-J}/3$ in this order. The mixed errors $-\partial Q_\sigma-S{\bf1}_{\sigma=J}p_\sigma$ are $-SV_{-J}/3,-2SV_{-J}/3$. On the whole cap $S\le2|\log(1+m)|$ and $t=N/3$, so $NS V_{-J}/V_J\le 6/e$.

The nonzero spatial modes agree term by term with the [outer-mass pole estimate](finite_thermal_critical_mass.md#outer-masses-and-the-whole-cap) and their full spin norms are nonnegative by the transverse-polarization Gram formula. In each spin the compact full norm is at least two thirds of the periodic Maxwell full norm and at least $V_J/3$. In the periodic zero mode the two full errors are $0,-2SV_{-J}$ and the two mixed errors are $0,-SV_{-J}$. Replacing that zero mode therefore changes each total error by at most $2SV_{-J}$. The periodic outer estimate bounds each initial error by its full spin norm times $C/N$, with a common $C$ for both signs of $m$. The two norm comparisons and $NSV_{-J}/V_J\le6/e$ give
$$
 \left|-\partial p_\sigma/p_\sigma-S\right|\le C'/N,\qquad
 \left|-\partial Q_\sigma/p_\sigma-S{\bf1}_{\sigma=J}\right|\le C'/N .
$$
Inserting these four bounds into the [two-spin determinants (1)](finite_thermal_negative_ward.md) gives an error bounded by $2C'/N$ around $S$ for $\widehat\delta/(2p_+p_-)$ and by $4C'S/N+2(C'/N)^2$ around $\operatorname{sgn}(m)S^2$ for $P/(2p_+p_-)$. All determinants here use the ordered vacuum units. On the cap $S\ge |m|/2$. Choose a fixed $K$ large enough to make the first error less than $S/2$ and the second less than $S^2/2$ for $N|m|\ge K$. Both outer intervals then have a positive denominator and the strict numerator sign of $m$.

On $|Nm|\le K$ the [compact physical-scaling theorem, (1)][compact] gives a positive limiting scaled denominator, uniformly on this compact interval, and convergence of the mass derivative of the ordered Ward ratio to one. For all sufficiently large periods its derivative exceeds $1/2$ there. At each such fixed period all the outer sign margins have positive minima in absolute value by compactness. The [compact expansion with one mass derivative][log] transfers those margins, the positive inner denominator and the strictly positive inner derivative simultaneously to sufficiently small $g>0$. The two inner endpoints have opposite signs, and strict monotonicity there proves existence, uniqueness and simplicity. The local root enclosure comes from the same full-probe central-window theorem. This fixed-period quantifier leaves the size of $g_N^*$ on the required common running family open.

Internal OpenAI Codex reviewers `transfer_review` and `scoring` checked both mass signs, the compact zero-mode errors relative to the full norms, and the whole-cap scope of the result.

The [all-period root enclosure](ward_all_period_roots.md) proves the explicit bracket $-840<N^4m_{*,N}(g)<-760$ on the original search interval for every $N=39,42,45,\ldots$ at sufficiently small fixed-period coupling.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2884479e96bbbca2c66eced24fe7853116d2fd2a
[nov]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#1-the-limiting-covariance-of-two-clovers-at-fixed-period
[log]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
