# Four one-history tests of the signed Ward numerator

Li Botao, human operator. OpenAI Codex, calculation. Wilson–Majorana B08.3.3, [Issue 107][issue], PR 268 input [fe44ae93][input], PR 292 comparison [d4373802][compact]. Use the [November QCD transported marker][qcd] and the [chiral same-partition reading][chiral]. The QCD definition seeds its carried density by multiplying the vacuum density by the marker. The chiral lemma uses its ferry and test-family hypotheses for integrability and a nonzero partition. Here the original oriented two-source Majorana cofactor supplies the marked density, including at a singular Wilson matrix; the [native transfer proof][domain] gives the strictly positive thermal partition at the auxiliary bare mass $m=-1/2$.

## Two clover readings in each temporal spin

At period $3\mid N$, $N\ge36$, the time separation is $t=N/3$. Write $p_\sigma$ for the full squared clover–gluino reading and $Q_\sigma$ for the real electric–full reading in temporal spin $\sigma=+,-$. Their centered time derivatives are $\partial p_\sigma,\partial Q_\sigma$. Use signed-vacuum units with the original antiperiodic seam, both thermal arcs, the full spatial sum and the original two-history numerator $P$. The partition is $Z_N$. Expanding the [spin determinant][spin] gives
$$
-\frac{P}{Z_N^2}
=(-\partial p_+)(2\partial Q_--\partial p_-)
 +(-\partial p_-)(\partial p_+-2\partial Q_+).                 \tag{1}
$$
Each product multiplies two independently integrated readings. Since the full source is electric plus magnetic, $2Q_\sigma-p_\sigma$ is the electric squared reading minus the magnetic squared reading. This cancellation uses the real mixed term at each clock. The strict signs of the four displayed factors suffice even when their magnitudes have different cutoff dependence.

In the complete compact weak-coupling coefficient at $m=-1/2$, both $p_\sigma$ are positive and all four margins hold simultaneously:
$$
-\frac{\partial p_+}{p_+},\;
-\frac{\partial p_-}{p_-}>\frac23,\qquad
\frac{\partial p_+-2\partial Q_+}{p_+},\;
\frac{2\partial Q_--\partial p_-}{p_-}>\frac25 .                \tag{2}
$$
The compact zero-spatial-mode term includes electric weight $2/3$ and opposite-spin magnetic weight $1/3$. Direct outward interval evaluation of the twenty periods through 93 and interval arithmetic on the [four all-period matrix boxes][boxes] give the following lower bounds, each multiplied by $10^{12}$. The columns follow (2) in order.

| Periods | Positive-spin full slope | Negative-spin full slope | Positive-spin contrast | Negative-spin contrast |
|---|---:|---:|---:|---:|
| $36,39,\ldots,93$ | 902278814395 | 908230109230 | 774948998330 | 774618822870 |
| $3\mid N$, $N\ge96$ | 682605073742 | 680138775522 | 406824543071 | 597156928418 |

In fact the same boxes give
$$
\frac{\partial Q_-}{\partial p_-}<\frac15<\frac23<
\frac{\partial Q_+}{\partial p_+}.
$$
Thus every separator in $[1/5,2/3]$ works on the compact readings. The interval refers to directions in this calculation; neither the original current mixing nor its physical fit has been changed. Relative comparison at $\beta=4\log N$ would suffice if each of the four actual readings in (2) exceeds zero. For instance, one-sided downward losses from the compact values bounded by $2/3,2/3,2/5,2/5$, respectively, preserve the strict margins. At $m=-1/2592$ the [compact first-cutoff result][cap] instead gives a positive numerator. Its mass interval and its sign are distinct from (2).

## A necessary and sufficient finite certificate at one interacting cutoff

For this section use the four **undivided** real cofactor polynomials for the original derivative readings. Integrate each against the pure Wilson probability and form the real two-by-two matrix with rows $(\partial p_\sigma,\partial Q_\sigma)$ in these units. Relative to the preceding signed-vacuum units this introduces the same strictly positive factor $Z_N/Z_{\rm g}$ in all entries, where $Z_{\rm g}$ is the pure Wilson partition. The sign of its determinant is the sign of $P$. In particular the Pfaffian and every saturation term belong to the polynomial, even when the cofactor has either sign on individual fields.

The determinant is strictly negative if and only if a rational matrix with positive determinant sends the first row, by right multiplication, into the open quadrant $(+,+)$ and the second into $(+,-)$. Indeed the target rows $(1,1),(1,-1)$ have negative determinant. Multiplying the inverse of the matrix of readings by that target supplies a real positive-determinant change of columns; the four strict signs persist in a rational neighborhood. The converse follows by expanding the transformed determinant. For (2) one can take the fixed matrix with rows $(-1,1),(0,-2)$, of determinant two. More general rational directions cover cases in which (2) fails on the interacting law. The changes of columns occur in the sign test alone.

For each of the resulting four polynomial functions $f$ on one history, take its indicated positive sign. Let $E$ be the sum of the six fundamental Wilson plaquette defects per site, each $1-\operatorname{tr}_{\bf2}(U_P)/2$. Use the source's link derivative $L_{ej}$ along $U_e\mapsto\exp(sT_j)U_e$, $T_j=-i\sigma_j/2$ in the original Pauli basis. At each finite cutoff, the pure Wilson mean of $f$ is positive **if and only if** there exist real polynomial vector-field coefficients $v_e^j$, which can be chosen rational in quaternion coordinates, satisfying everywhere on the product of link groups
$$
 f-\sum_{\substack{e,j\\\mathrm{links,\ colour\ generators}}}
 \big[L_{ej}v_e^j-\beta (L_{ej}E)v_e^j\big]>0.                         \tag{3}
$$
Haar integration by parts with weight $e^{-\beta E}$ proves sufficiency. A pointwise lower bound in (3) also bounds the actual one-history integral in pure Wilson probability units. Four such bounds in the orientation of (1) give the two-history strict margin with both products. The following construction proves necessity quantitatively.

There are $4V$ links for $V=N^4$ and $0\le E\le12V$. Set $K=12\beta V$ in this proof, the maximum exponent in the Wilson weight. For an integer $k\ge\max(12,8K)$ use the polynomials
$$
 r=\sum_{\substack{0\le j\le k\\\mathrm{Taylor\ orders}}}(\beta E)^j/j!,
 \qquad
 b=e^{-K}\sum_{\substack{0\le j\le k\\\mathrm{Taylor\ orders}}}(K-\beta E)^j/j!.
$$
The factors $e^{-\beta E}r$ and $e^{\beta E}b$ are lower-tail probabilities of independent Poisson variables of respective means $\beta E$ and $K-\beta E$. A total count at most $k$ puts both counts at most $k$. Consequently $0\le1-rb\le\Pr(\mathrm{Pois}(K)>k)\le K^k/k!$. The last inequality follows by summing from $k+1$ using successive ratios bounded by $K/(k+2)$. Let $c=\int bf\,dU/\int b\,dU$ for product probability Haar $dU$. Then $p=b(f-c)$ has zero Haar mean and $\|p\|_\infty\le2\|f\|_\infty$.

Average $p$ over successive links. If $h$ is the polynomial after the previous link averages, its difference from its average over link $e$ is an ordinary divergence on that link. Its vector field is the Haar integral over $g\in SU(2)$ of
$$
 -\int_0^1 (\log g)\, h(\ldots,\exp(s\log g)U_e,\ldots)\,ds .
$$
Choose a measurable anti-Hermitian traceless logarithm with operator norm at most $\pi$. A value at $-I$ can be assigned arbitrarily among its such logarithms. The left generator in the direction $\log g$ commutes with $\exp(s\log g)$, so the divergence integrates the negative path derivative and gives precisely $h-\int h\,dU_e$. The coefficients are polynomials in the original quaternion links of degree at most $\deg p$, since the substitution on the integrated link is linear. Denote the collected coefficients by $H_e^j$. Telescoping gives $\sum L_{ej}H_e^j=p$. For each plaquette incident on $e$, the absolute derivative of the fundamental half-trace in direction $\log g$ is at most $\pi$ by unitarity, also for an inverse traversal. Each link belongs to six plaquettes. Thus
$$
 \left|\sum_{\substack{e,j\\\mathrm{links,\ colour\ generators}}}
       (L_{ej}E)H_e^j\right|\le 6\pi(4V)\|p\|_\infty .
$$

Take $v_e^j=rH_e^j$. The weighted divergence in (3) equals $rb(f-c)$ minus $\beta(\beta E)^k/k!$ times the last sum. Since $6\pi\beta(4V)=2\pi K\le k$ and $K^k/k!\le (eK/k)^k\le2^{-k}$, the uniform distance between $f$ minus this divergence and $c$ is at most $2(k+1)2^{-k}\|f\|_\infty$. The mean of $f$ differs from $c$ by at most the same bound. Therefore the uniform distance to the **actual pure Wilson mean** is at most
$$
 4(k+1)2^{-k}\|f\|_\infty\le2^{-\lfloor k/2\rfloor}\|f\|_\infty,
 \qquad \deg(v_e^j)\le\deg(f)+8k.                                     \tag{4}
$$
The numerical inequality holds at $k=12,13$ and persists on increasing $k$ by two. A strictly positive mean admits a $k$ giving strict positivity in (3). Coefficientwise rational approximation preserves the finite polynomial and derivative accuracy on the compact domain. Conversely, a proposed rational field can be verified using rational interval boxes in quaternion coordinates on $[-1,1]$, discarding boxes disjoint from a unit sphere. Arbitrarily fine boxes and certified enclosures of $4\log N$ terminate for a strictly positive polynomial on the product of spheres, by compactness and continuity. This avoids requiring known values of the Haar integrals defining $c$ to verify a proposed field. The number of coefficients and boxes can be very large.

## An explicit conditional certificate with a complete mark

Condition on all links except one under the pure Wilson weight. In the [six-staple frame][staple], let $x$ be the aligned real quaternion coordinate and $s\ge0$ the staple strength, so the conditional density is proportional to $e^{s x}$ against Haar. If the staple vanishes choose any reference frame and take $s=0$. Write $h=s/[3(s+4)]$. For every real cofactor polynomial $F$ with its full dependence on this link, the conditional expectation satisfies
$$
 \mathbb E_s[xF]
 =\mathbb E_s\!\left[\left(\frac{s}{s+4}
      +s h(1-x)(1-x^2)\right)F\right]
 +4\mathbb E_s\!\left[(1/3-hx)
       \sum_{\substack{j=1,2,3\\\mathrm{Pauli\ generators}}}
                   (L_{ej}x)(L_{ej}F)\right].                          \tag{5}
$$
Indeed $\sum_j L_{ej}^2x=-3x/4$ and $\sum_j(L_{ej}x)^2=(1-x^2)/4$ in this basis, by quaternion multiplication. Use $v_e^j=-4(1/3-hx)L_{ej}x$ in the conditional weighted divergence. Direct expansion gives $x-\operatorname{div}_s v=s/(s+4)+s h(1-x)(1-x^2)$. Testing against $F$ and integrating by parts gives the positive derivative sign in (5). For $F=1$ this recovers the known conditional staple lower bound and gives its exact positive remainder when $s>0$. For the original signed readings the final term differentiates the complete cofactor and the clovers. Equation (5) is an identity at the running stiffness and both mass endpoints.

Distinct internal OpenAI Codex reviewer `scope_review` checked the determinant orientation, corrected the left-generator primitive, independently tested the polynomial divergence at three truncation degrees, and replayed the twenty finite periods and four uniform boxes. [Exact replay](check_ward_orientation.py). To run the compact check, fetch PR 292 at the pinned commit, extract the three named inputs from its research directory into a temporary directory, and run `python3 -IB check_ward_orientation.py --source-dir DIRECTORY`. This reruns the complete finite prefix and uses the stored, independently reviewed uniform tail enclosures. The native estimate still needed is a positive margin for four actual one-history means in suitable directions on the same family at every required cutoff. Equations (3)–(4) allow a certificate search at any fixed cutoff. They do not provide the sign of those means or the cutoff-uniform tuning trajectory.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fe44ae9327ac26feaff3bd07a732de9691d3f89a
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_uniform_matrix_margin.md
[boxes]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_uniform_matrix_receipt.jsonl
[domain]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_mass_domain_and_current_positivity.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L167-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[spin]: finite_thermal_negative_ward.md
[cap]: fixed_period_compact_ward_sign.md
[staple]: independent_wilson_link_marginal.md
