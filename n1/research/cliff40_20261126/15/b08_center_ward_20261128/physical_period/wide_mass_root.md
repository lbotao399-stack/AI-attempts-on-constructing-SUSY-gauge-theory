# The original Ward quotient on a wider bare-mass interval

Li Botao, human operator. Calculation by OpenAI Codex, November 30, 2026. Issue 149, Wilson–Majorana B08.3.

Use the complete original spatially averaged point probe, the spatially summed sinks at $t=N/3,t\pm1$, the antiperiodic fine gluino and both original spin projections. Each record has time origin zero and 48 pure Wilson heat-bath sweeps at $\beta=4\log N$. The gauge-field initialization is recorded as cold or hot. Both histories have their own source integral. [Original Ward condition](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md) · [Direct running-mass data](ward_running_pilot.xz)

## A unique regular root at period 45

For the hot field with seed 30004501, the two original directed products are $P=s_2\tau_1-s_1\tau_2$ and $\delta=c_1\tau_2-c_2\tau_1$. Put $u=256m/9$. On every indicated gauge tube at this time origin, the exact physical quotient of the conditioned integrals has one simple zero on $|m|\le9/256$. The entries below hold over that entire mass interval. The last column is the derivative with respect to the bare mass.

| Maximum link chord | Strict bare-root interval | $10^{18}\delta$ | $10^{18}\partial_u P$ | $10^3\partial_m(P/\delta)$ |
|---|---|---|---|---|
| $2^{-70}$ | $(89975,89987)/10^7$ | $(-5150304,-252177)$ | $(85608,2461787)$ | $(-61523,-2435)$ |
| $2^{-56}$ | $(43,47)/5000$ | $(-5165362,-247210)$ | $(30468,2589280)$ | $(-80152,-1274)$ |

In each case the endpoint numerator intervals satisfy $P(m_-)<0<P(m_+)$. The strictly negative denominator makes the zero admissible and the positive numerator derivative proves uniqueness. The quotient derivative is bounded directly by $(\delta\partial_uP-P\partial_u\delta)/(r\delta^2)$, with $r=9/256$. The original narrower cap ends at $1/2592<43/5000$. A separate 32-cell replay with its original radius gives $874/10000< P/\delta<1029/10000$ throughout $|m|\le1/2592$ even on the larger tube. The unrestricted signed gauge integral requires control of the complement.

The [four archived degree-16 curves](wide_mass_curves.xz) have SHA-256 `abb11ea04b84d8dabf7c03a0c6445d7581ed1104728a314035f8663c230c6dc6`. Each of the four cluster tasks exited zero. The admitted executable had SHA-256 `1b59ac6d0c5b6cfe3084373aad137bb1133c35b195d1257647e484270d532236`. The rational replay verifies the four configuration keys, 272 mass-term records, 16 sink-norm records, exact agreement of the four reported dyadic floors with the direct runs, and overlap with all 48 independently solved endpoint-row intervals. The worker streams identify fields by generator parameters and time origin. No link-buffer digest is present in these four streams.

Across the 64 equal cells in $|m|\le9/256$, after enlarging for the chord-$2^{-70}$ conditional tubes, the two-history signs are

| $N$ | Initialization | $10^{18}P$ | $10^{18}\delta$ |
|---:|---|---|---|
| 36 | Cold | $(-629574,-163424)$ | $(-7971235,-2275911)$ |
| 36 | Hot | $(8397915,33014963)$ | $(48150533,211567988)$ |
| 45 | Cold | $(-38383,-18480)$ | $(-31275,-19829)$ |
| 45 | Hot | $(-1507726,178210)$ | $(-5150304,-252177)$ |

## Exact mass and derivative of the residual

The [worker](ward.cpp) retains degree $d=16$. For each spin column it measures the dyadic iterates $v_j$ on one field and the norms of their independently enclosed residuals
$$
 e_0=b-D_0v_0,\qquad e_j=-v_{j-1}/2592-D_0v_j\quad(1\le j\le d).
$$
Here $b$ is the original source and $D_0$ is the massless adjoint Wilson matrix. Let $r>0$ be a bare-mass radius below the [same-field kinetic floor](neumann_columns.hpp) $g$. Put $m=ru$, $-1\le u\le1$, and $q=2592r$. With $D_m=D_0+mI$ the exact polynomial residual is
$$
 b-D_m\sum_{j=0}^{d}(qu)^jv_j
 =\sum_{j=0}^{d}(qu)^je_j-rq^d u^{d+1}v_d.
$$
The sums enumerate polynomial degrees. The right side and its $u$ derivative have respective uniform norm bounds
$$
 E=\sum_{j=0}^{d}q^j\|e_j\|+rq^d\|v_d\|,\qquad
 E_1=\sum_{j=1}^{d}j q^j\|e_j\|+(d+1)rq^d\|v_d\|.
$$
For a measured sink row $L$, $h=g-r>0$ gives $\|D_m^{-1}\|\le h^{-1}$. Since $\partial_u D_m^{-1}=-rD_m^{-2}$, the errors in the calculated row and its $u$ derivative are respectively bounded by
$$
 \|L D_m^{-1}\|E,\qquad \|L D_m^{-1}\|(E_1+rE/h).
$$
One can use $\|L\|/h$ for the first factor. If a zero-mass adjoint iterate $y$ is available with $\|L^\dagger-D_0^\dagger y\|\le e$, the identity $D_m^\dagger y=D_0^\dagger y+ruy$ gives the alternative $(1+r/h)\|y\|+e/h$. The [rational replay](replay_mass_curve.py) sums the four spin-column errors for each projection and scales the degree-$j$ intervals by $q^j$ before interval Horner evaluation. For $r=1/2592$ the earlier coefficients, residuals and slopes are identical, including all 18 records in the four-origin and period-48 regression sets and the four available tighter dual bounds. A derivative with respect to the physical bare coordinate $m$ equals the reported $u$ derivative divided by $r$.

## Original signed conditioning on an open set

Use $r=9/256$ and the exact certified $g>1/20$ for these four fields. Around each field take the open set of all configurations within fundamental-link quaternion chord $0<\eta\le2^{-56}$ in every link, together with all spatial translations and local gauge transforms of this set. Retain the specified time origin. For any configuration inside, after undoing such a symmetry let $D_m$ denote its Wilson matrix and $D_m^{(0)}$ the anchor matrix. The original [link and source perturbation estimates](ward_fibers.md) give
$$
 \|D_m-D_m^{(0)}\|\le8\eta,\qquad
 g-r-8\eta>1/128,\qquad
 \|D_m^{-1}-(D_m^{(0)})^{-1}\|\le8\cdot128^2\eta .
$$
Mass continuation fixes the positive Pfaffian branch. Each of the $12N^4$ singular values exceeds $1/128$, and each of the $6N^4$ plaquette prices is at most two. The unnormalized Wilson–Majorana vacuum mass of this event thus exceeds
$$
 128^{-6N^4}e^{-12\beta N^4}(\eta^3/16)^{4N^4}>0
$$
because the event contains a product of $4N^4$ fundamental Haar caps, each of probability greater than $\eta^3/16$. [Haar cap calculation](../reviews/endpoint_parts.md) Its conditional probability, normalized by its own positive mass, is well-defined. The two signed histories can be drawn independently. Under this spatially translation-invariant conditioning the integrated spatially averaged source agrees exactly with the integrated original point probe.

For a single spin projection there are four column contractions. The source and sink norms are bounded by $12N^{-3/2}$ and $12N^{3/2}$, with variations bounded by $48\eta N^{-3/2}$ and $48\eta N^{3/2}$. For two inverses $G,G_0$, their squared difference obeys $G^2-G_0^2=G(G-G_0)+(G-G_0)G_0$. Thus a complete fieldwise row $f$, and its $u$ derivative, differ from their anchor values by at most
$$
 4(2\cdot48\cdot12\cdot128+12^2\cdot8\cdot128^2)\eta<2^{27}\eta,
$$
$$
 4r(2\cdot48\cdot12\cdot128^2+12^2\cdot16\cdot128^3)\eta<2^{30}\eta .
$$
Let $\mathbb E$ now be the normalized original signed integral on that open set. Differentiation of its positive Pfaffian gives
$$
 \partial_u\mathbb E f=\mathbb E\partial_u f+
 \operatorname{Cov}\!\left(f,\tfrac r2\operatorname{tr}D_m^{-1}\right).
$$
Here covariance means $\mathbb E(fX)-(\mathbb E f)(\mathbb E X)$. Subtract the spatially averaged anchor row from the first argument and the common anchor score $X_0=(r/2)\operatorname{tr}(D_m^{(0)})^{-1}$ from the second. The score variation satisfies
$$
 |X-X_0|\le6rN^4\cdot8\cdot128^2\eta<2^{37}\eta .
$$
The covariance has modulus less than $2^{65}\eta^2$. Thus the normalized row differs from the anchor by less than $2^{27}\eta$, and its $u$ derivative by less than
$$
 2^{30}\eta+2^{65}\eta^2<2^{31}\eta.
$$
These same bounds hold for every mass-independent, spatially translation-invariant nonnegative reweighting supported in the stated set with positive integral. The two histories may even have different such weights. The [wide-root replay](replay_wide_root.py) enlarges every coefficient-evaluated row and derivative by these errors before forming either product.
