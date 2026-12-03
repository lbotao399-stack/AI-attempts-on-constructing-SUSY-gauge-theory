# Bare-mass derivatives of the unrestricted Ward integral after time-slab elimination

Wilson–Majorana B08.3.3, [Issue 107][issue], input [0bceb18c][input]. The November massive-QCD [Schur.push][qcd] shears the entire inserted polynomial when the eliminated block is invertible. The November chiral [Journey.paid][su5] requires the original marked integral and a nonzero vacuum. Here the [single-Majorana shear](partial_integration.md) acts on the original antiperiodic Wilson field. Its mass insertions and signed vacuum are estimated below.

Use the [two-arc construction][slabs] with thermal period $N=3t$, volume $V=N^4$, stiffness $\beta=4\log N$, shorter separation $R=2\lfloor c_*\beta^{1/64}/2\rfloor$, singular threshold $\Lambda=1/\sqrt R$ and slab length $\ell=1+\lceil16\log N/\log(1+\Lambda)\rceil$. The two disjoint arcs are measured between the original source and sink, allowing the centered lags $t,t\pm1$. For a requested $D>0$ use $k=\lceil(D+24)N/(10R\log N)\rceil$. For a specified test, retain a history when at least one arc has fewer than $k$ qualifying slabs. Apply the test at the original probe before averaging independent origins. The whole-history version keeps any field with at least one retained origin.

Let $F$ be either undivided two-history Ward determinant kernel or a real unit contrast of them. Denote the restricted kernel by $F_{\rm retained}$ and integration with the two original Wilson weights by the norm $\|\cdot\|_1$ when the absolute value is taken. All derivatives below are at fixed $\beta$.

## A transmission test at the mass being differentiated

Use the running strip $-b/\beta\le m\le C_0/\beta$ in $|m|\le1/2592$, with $0<b<77/100$ and $C_0>0$ fixed. Let $a=\max(c_b/\beta,m)$ be the [clipping threshold][clip]. Qualify an invertible Dirichlet slab when the bracket in [the two-arc estimate (3)][slabs] is at most $N^{-10}$ at this target mass. Freeze the indicator while varying the bare mass $m+w$. With $Z$ the original signed vacuum and $\mathcal W(t)$ the [physical current Wronskian][clock], for each fixed $0<c<4/21$, uniformly for integers $0\le j\le cN/(R\log N)$ and all sufficiently large admitted $N$,
$$
 \left\|\left.\partial_w^j
 \frac{F(m+w)-F_{\rm retained}(m+w)}{Z_{m+w}^2}
 \right|_{w=0}\right\|_1
 \le e^{-DN/R}\lambda_{\min}(\mathcal W(t)).
 \tag{1}
$$

The charge matrix $C$ contains six unit skew pairs per site. The coefficient of a scalar mass shift in $C D_m+wC$ inserts one pair at the same site. The $j$th derivative sums ordered choices of $j$ distinct pairs across the two histories, hence at most $(12V)^j$ terms. This counts the Taylor factorial. Examine a deleted rooted product and one such choice. Select $k$ qualifying slabs on each arc of one failed history and omit every selected slab touched by a mass pair. At least $k-j$ survive on each arc. The touched slabs stay in the exterior. Any canceled transmission on each of the two arcs separates the probe from the sink. Every resulting component has an even number of coordinates and contains both legs of each on-site mass pair assigned to it. The two pin components thus each have an odd insertion. Their Grassmann integrals vanish, including at a singular exterior. This uses the matrices and their Schur updates only at $w=0$.

Expand the commuting finite differences in [the two-arc proof][slabs] on the surviving slabs. Each additional mass pair pays $a^{-1}$ in the complementary Pfaffian. Write $H_a$ for the product of clipped paired singular values on a history. The physical clipping integral is at most $2Z_m$. With the original spatial sheets, both endpoint pairs together cost $C a^{-2}$. Thus for $j<k$,
$$
 Z_m^{-2}\left\|\left.\partial_w^j(F-F_{\rm retained})(m+w)
                              \right|_{w=0}\right\|_1
 \le C a^{-2}N^{-10k}(12V N^{10}/a)^j .
 \tag{2}
$$

For the vacuum the same exterior bound with no pins and the binomial expansion yield
$$
 |Z_{m+w}/Z_m-1|
 \le 2[(1+|w|/a)^{6V}-1]\le 2(e^{1/8}-1)<1/2,
 \qquad |w|\le a/(48V).
$$
Cauchy's formula gives $|(Z_m^{-2})^{(r)}|\le4Z_m^{-2}r!(48V/a)^r$ for order $r$. For $r\le j\le N$ use $r!\le N^r$ in the product rule for (2); the resulting binomial sum costs at most $(C V N^{10}/a)^j$. Division by the Wronskian costs at most $C\beta^2 R^{17}e^{64(t-R)/R}$. The upper limit of the logarithm of the relative error, multiplied by $R/N$, is at most
$$
 -(D+24)+64/3+14c=-D-8/3+14c .
$$
Here $\log(1/a)/\log N\to0$, and $j<k$ in the stated range. This proves (1). Taking positive or negative parts **after** differentiation preserves (1) by the real Lipschitz bound. Derivatives of the original sign parts at their zeros require separate information.

## One transmission test along the running-mass interval

Use the same $k,\ell$ and the common radius $c_b/(48\beta V)$. Qualify a slab if its Dirichlet matrix is invertible throughout the closed complex neighborhood of that radius about the real running strip and its left-to-right Schur block has trace norm at most
$$
 (c_b/\beta)\log(1+N^{-10})
$$
everywhere in that neighborhood. This defines one measurable test, independent of the target mass. Invertibility on the compact set gives a strictly positive minimum singular value. The supremum of the continuous norm there can be tested on a countable dense subset.

Every slab of singular floor at least $\Lambda$ at mass zero qualifies eventually. Indeed throughout this neighborhood the absolute mass is at most $\Lambda/32$. Conjugate consecutive time slices by $e^{\zeta h}$ with $\zeta=\log(1+15\Lambda/16)$. The remaining inverse floor is at least $\Lambda/32$. Concavity of the logarithm gives $e^{-\zeta(\ell-1)}\le N^{-15}$. The boundary rank and the two temporal hops bound the trace norm by $C N^3 N^{-15}/\Lambda$. This is below the stated threshold for large $N$.

On the disk about any admitted real $m$ the original cut identity now holds directly at each complex mass. The singular values move by at most $|w|$, so $H_a(m+w)\le e^{6V|w|/a}H_a(m)$. Using the vacuum disk above gives the uniform complex $L^1$ bound $C a^{-2}N^{-10k}$ for the normalized deleted kernel. The indicator and the gauge density are fixed. Cauchy's integral inequality therefore bounds its $j$th derivative by
$$
 C a^{-2} N^{-10k} j!\,(48\beta V/c_b)^j .
$$
Since $j!\le N^j$ for $j\le N$, (1) holds for this single test for every fixed $c<8/15$. The test allows comparison of the same restricted integral at two masses; the retained signed integral still needs an endpoint margin.

## Both signs of the pure numerator at the fixed negative endpoint

For the fixed endpoint, qualify a slab when its Dirichlet singular floor at zero mass is at least $\Lambda$. The [disjoint trial boxes][slabs] give an action cost even when the target mass is the fixed endpoint $-1/2592$. To see this, take the box side $L=\lceil C_*/\Lambda\rceil$ with $C_*$ large enough that a box with internal angular action at most one supplies a zero-mass trial vector with $\|D_0\psi\|<\Lambda\|\psi\|$. A slab with floor at least $\Lambda$ can contain none of these boxes. It contains at least $cN^3\ell/L^4$ disjoint boxes. For a rejected origin, one arc alone supplies $k$ such slabs. With $Q$ the sum of $1-|\operatorname{tr}_{\bf2}U_p/2|$ over plaquettes, disjoint internal faces yield
$$
 E\ge Q\ge c k N^3\ell\Lambda^4
          \ge c_D V/R^{5/2}.
 \tag{3}
$$

For fixed probes set $M_\pm=\int F_\pm e^{-\beta(E_1+E_2)}\,dU_1dU_2$, where $F_\pm=\max(\pm F,0)$. On a rejected pair extract half the Wilson weight on one failed field using (3). The cofactor is at most $e^{CV}$ everywhere on the bare cap. The [pure Wilson pressure][action] at $\beta/2$ versus $\beta$ costs $e^{CV}$; the [fixed-probe lower bound][odds] gives $\log M_\pm\ge-9V\log\beta-CV$ for each sign of every unit contrast. These estimates imply that, for some $d_D>0$ and all sufficiently large admitted periods,
$$
 0\le
 \frac{\int (F_\pm-(F_{\rm retained})_\pm)
                 e^{-\beta(E_1+E_2)}\,dU_1dU_2}{M_\pm}
 \le e^{-d_D\beta V/R^{5/2}},
 \qquad |m|\le1/2592 .
 \tag{4}
$$
In particular (4) includes $F=P$ itself at $m=-1/2592$. For translation-averaged insertions the same absolute error bound holds in units of the total absolute integral by the [cap-uniform pressure][pressure] and the triangle inequality through the origin averages.

For the unmarked Pfaffian use the same extraction, $|p_m|\le e^{CV}$ and the [signed lower bound][action] $Z_m\ge(1+m)^{6V}Z_{\rm g}(\beta)$, where $Z_{\rm g}$ is the pure gauge partition. Dividing by $Z_m$ shows that the restricted signed vacuum is positive, and differs from $Z_m$ by a relative error at most $e^{-d_D\beta V/R^{5/2}}$ after decreasing $d_D$. Translation invariance gives the same restricted vacuum at every origin. Replacing $Z_m^2$ by this restricted vacuum squared in the retained sign masses preserves the relative precision of (4). The estimate controls both opposing weights. Their ordering in the unrestricted integral is open.

Run the [exact replay](check_two_arc_ward_slabs.py) with `python3 -IB check_two_arc_ward_slabs.py`. Three rational antiperiodic rings include one singular full matrix. At eighteen mass-insertion placements per ring, direct finite differences of the pin Pfaffian agree with the inserted complementary Pfaffian. All 432 surviving-slab cut evaluations satisfy the parity and inclusion–exclusion identities. Thirty of the tested derivatives are nonzero.

Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer transfer_review checked the insertion parity, normalization disk and derivative range, and supplied the action estimate for the zero-mass test. The published QCD and chiral declarations are used within their stated hypotheses.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0bceb18c3f0365ed00dbe65a29fea795202d4f59
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[slabs]: two_arc_ward_slabs.md
[clock]: physical_clock_signed_low_overlap.md
[clip]: all_period_clipped_normalization.md
[action]: ward_low_action_excision.md
[odds]: fixed_probe_ward_center_signs.md
[pressure]: absolute_ward_contrast_pressure.md
