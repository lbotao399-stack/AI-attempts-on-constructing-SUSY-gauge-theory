# Absolute weight of the Ward denominator in physical current units

Wilson–Majorana B08, [Issue 107][issue]. Use the [original Wilson–Majorana source ordering][spin], period $N=3t\ge36$, $\beta=4\log N$, volume $V=N^4$ and true signed partition $Z_m$. For the independently integrated two-history kernel $F=uP+v\widehat\delta$, take real coefficients $u^2+v^2=1$. Use either the original fixed probe in each history or its independent translation average. Write $\rho=e^{-\beta(E_1+E_2)}$ for the two original Wilson weights. Symmetrize the kernel under exchange of histories. The unsymmetrized absolute integral is at least the symmetrized one by convexity.

Let $\mathcal W(t)$ be the [physical current Wronskian matrix][wr]. For a numerical $C$ independent of period, mass and contrast, the physical absolute weight satisfies
$$
 \frac{\displaystyle\int |F|\rho\,dU_1\,dU_2}{Z_m^2}
 \ \ge\ \frac{|v|}{C V^3(1+\beta)^{15}}\,
 \langle e_E\otimes e_E,\mathcal W(t)(e_E\otimes e_E)\rangle .
                                                                    \tag{1}
$$
Here $e_E=(1,0)$ in the original electric–magnetic current plane. This is a lower bound on the original signed cofactor's total variation. The signed denominator itself is an integral of that cofactor with its orientation. [November marked normalization][su5]

## Exact electric projection on both histories

Let $g_e$ change the sign of a fundamental temporal link in either history. Its adjoint hop and every Majorana cofactor are fixed. Each fundamental clover leaf changes by the product of its edge signs. The two leaves in each row have disjoint edges at the specified lags. A magnetic leaf contains zero temporal edges and an electric leaf contains two. Every term of either determinant contains a mixing sink, which is electric. On this polynomial space the operator
$$
 L=\tfrac14\sum_{e\;\mathrm{temporal\ links\ of\ both\ histories}}(I-g_e)
$$
has eigenvalue $r$ on each term with $r$ electric leaves, where $1\le r\le4$. Hence $\Pi=(L-I)(L-2I)(L-3I)/6$ keeps exactly the four-electric-leaf sector. It commutes with exchange and translation averaging.

The original undivided coefficient and all sums of its center translates have degree at most five in each link quaternion by the [one-link degree bound][degree]. Fix the other links. On the unit three-sphere the conditional Wilson weight is proportional to $e^{H\cdot u}$ with $|H|\le6\beta$. For a polynomial $p$ of degree at most five,
$$
 \sup_{S^3}|p|\le C(1+|H|)^5
 \frac{\int_{S^3}|p(u)|e^{H\cdot u}\,du}{\int_{S^3}e^{H\cdot u}\,du}.
$$
Take a stereographic chart at the weight maximizer and write $p=P(z)/(1+|z|^2)^5$, where $P$ has degree at most ten. The normalizing integral is at most $C e^{|H|}(1+|H|)^{-3/2}$ by the radial Haar density $\sin^2\theta\,d\theta$ and $1-\cos\theta\ge2\theta^2/\pi^2$. On the cube $|z|_\infty\le r_0=c/\sqrt{1+|H|}$ the normalized density is at least $c'/r_0^3$. Scaling that cube to unit size and applying equivalence of norms on the fixed polynomial space bounds the coefficient of $z^\alpha$ in $P$ by $C r_0^{-|\alpha|}$ times the conditional mean of $|p|$. Since $|z^\alpha|/(1+|z|^2)^5\le1$ for $|\alpha|\le10$, this proves the bound, including the chart's omitted point by continuity. Thus the weighted $L^1$ norm of $g_e$ on the relevant polynomials is at most $C(1+\beta)^5$. There are $2V$ temporal links. Three applications of the resulting bound for $L-jI$ give $\|\Pi F\|_1\le C V^3(1+\beta)^{15}\|F\|_1$.

With only electric leaves the native current relation gives $s=-\tau$, where $s$ is the centered supercurrent column and $\tau$ the centered mixing column. Thus the symmetrized numerator vanishes after projection. In the two-electric sector write $c_1,c_2$ for the scalar and temporal-gamma traces of the mass column. The [native spin equations][spin] give $\tau=(\partial c_2,\partial c_1)$, where $\partial$ is the centered time difference. After the independent Wilson integrations in original vacuum units, $c_2=G_{+,EE}+G_{-,EE}$ and $c_1=G_{+,EE}-G_{-,EE}$, with $G_{\pm,EE}$ the two diagonal electric transfer readings. For an ordered kernel the projected numerator also has zero integral since the two integrated columns are proportional. Consequently
$$
 \frac{1}{Z_m^2}\int \Pi F\,\rho\,dU_1\,dU_2
 = v(c_1\partial c_1-c_2\partial c_2)
 =-2v\,[G_{+,EE}\partial G_{-,EE}+G_{-,EE}\partial G_{+,EE}].
$$
The last expression is $v$ times the electric quadratic form in (1). The polynomial norm bound for $\Pi$ proves (1).

## Relative accuracy for the opposing weights

On the [running-mass strip][clip] $-b/\beta\le m\le C_0/\beta$ in the bare cap, with $0<b<77/100$ and fixed $C_0>0$, the [two-arc excision][slabs] bounds the absolute change in each sign part in true $\lambda_{\min}(\mathcal W)Z_m^2$ units. For $\widehat\delta$ one may divide those errors by the actual total $\int|\widehat\delta|\rho$ instead. Indeed (1) pays at most a polynomial factor. The same holds for $F$ whenever $|v|\ge N^{-K}$ for a fixed $K$. Increasing the requested rate by one absorbs that polynomial because $\log N=o(N/R)$, where $R=2\lfloor c_*\beta^{1/64}/2\rfloor$ is the shorter Wronskian scale.

For the fixed probe let $M_\pm=\int F_\pm\rho\,dU_1\,dU_2$ be its two original sign masses. The [local probe center comparison][odds] gives each mass at least $(M_++M_-)/(1+\cosh(32\beta))$. The slab deletion works at a fixed probe with a spatially summed sink as well: the endpoint norms cost at most $C N^{3/2}$ per row and the two free time arcs are the same. Thus for $|v|\ge N^{-K}$ the signed mass deleted from **each sign part**, in units of that sign part's own mass, is bounded in absolute value by $e^{-DN/R}$ for each prescribed $D>0$, after choosing the slab cuts for a sufficiently larger rate. The centered operators, gauge law and vacuum are those of the original physical integral. For the fully translation-averaged kernel (1) gives the relative estimate in units of its total absolute weight.

In particular at the matched negative mass $m=-12/(25\beta)$ both fixed-probe sign masses for $F=\widehat\delta$ obey
$$
 \lim_{N\to\infty}\frac1N\log\frac{M_\pm}{Z_m^2}=0 .
$$
The lower bound follows from the [Wronskian floor][clock] and (1), and the upper bound from angular clipping and the polynomial norms of the two source sheets. This determines their exponential rate at speed $N$. Their difference relative to either mass remains undetermined.

## Fixed positive endpoint

At $m=1/2592$ the Pfaffian is pointwise positive. The real part of every Wilson matrix is bounded below by $mI$. Conjugating by $\exp[\zeta\,\mathrm{dist}(h,0)]$ on the time circle, with $\zeta=\log(1+(1-1/N)m)$, changes the two temporal hops together by norm at most $e^\zeta-1$. They act on complementary temporal spin spaces, including at the seam. Thus the inverse block between the sheets costs at most $(N/m)e^{-\zeta(t-2)}$. Including both independent histories and their polynomial source norms gives an upper exponential rate per $N$ of $-(2/3)\log(1+m)$ for the normalized total variation. The [matching electric Wronskian rate][wr] in (1) gives, for fixed $v\ne0$,
$$
 \lim_{N\to\infty}\frac1N\log
       \frac{\int |F|\rho\,dU_1\,dU_2}{Z_m^2}
 =-\frac23\log(2593/2592).
$$
Both fixed-probe signs have that same rate by the polynomial local-odds comparison. At the fixed negative endpoint $-1/2592$, (1) still applies, but the cited Wronskian rate and angular clipping comparison do not cover that mass.

Human operator Li Botao. OpenAI Codex calculation and independent internal OpenAI Codex review by transfer_review of the electric projection, the source normalization and the absolute lower bound. [Finite replay][replay]

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[wr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[su5]: ../chiral/MAJORANA_SOURCE_BRIDGE.md
[slabs]: two_arc_ward_slabs.md
[clip]: all_period_clipped_normalization.md
[clock]: physical_clock_signed_low_overlap.md
[odds]: fixed_probe_ward_center_signs.md
[replay]: check_two_arc_ward_slabs.py
[degree]: absolute_ward_contrast_pressure.md#unrestricted-haar-integral
