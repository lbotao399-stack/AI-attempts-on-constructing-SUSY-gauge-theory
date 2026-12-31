# Which original source estimates supply the two rows?

This is an analytic application at fixed period on the final constant stretch of the increasing schedule. The Lean entry takes [signed inputs](SeaChiral/Line.lean) and the original vacuum budget as hypotheses. We specify the stronger analytic information used to obtain those scalar inputs. In particular a real-axis upper bound for a positive reading on the previously selected sea trajectory alone would be insufficient.

## 1. Two radii and one history

Adopt [Interval (1)–(2)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md), [Start (1)–(2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md) and their hypotheses on the fitted hierarchy and the RG steps. Hold the period, plateau, ratios and observing level $s$ fixed before sending $N$ up on the prescribed candidates. Denote the counting mesh by $a=a_N$ and put
$$
 \tau=\sqrt{x_N},\qquad u=\lceil N^\theta\rceil,\qquad
 R=L^{-\lceil\sqrt u\rceil},\qquad y=a^2 e^{-\tau}.
$$
Here $0<\theta<1$. Use $R$ for the **dimensionless** radius in $z=m/a$ and $y$ for a **bare** probe. They correspond to two different uses of the letter rho in the sources. Eventually $y/a\le R$. We take $0<t\le y$. Our only vacuum upper bound comes from [Positive (1)](../overlap_adjoint_20261205/SharpResonance/positive.md),
$$
 Z_t/Z_0\le 1+P_N\left(e^{-2\tau}+a^{1-10^{-9}}\right)
$$
where $P_N$ denotes a polynomial upper bound, allowed to change from line to line. The last power of $a$ is eventually at most $e^{-2\tau}$ by the geometric mesh and affine $x_N$. Neither a bound at $q_N$ nor one on the ratio $Z_{aR}/Z_0$ is used.

Take the product Haar law of the fine links and the original conditional auxiliary kernels above them, with gauge weight $g$ outside that probability law. Equivalently $g\,d\mu$ here is the pre-Pfaffian measure in Positive. All columns, indices, projections, comparisons and their paired partners refer to one record. In [Analytic §3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md) write
$$
 b(z)=e^{-b_N(z)}/Z_0,\qquad |b(z)Z_{az}-1|\le P_N R
$$
on the real interval. Thus $|b(t/a)Z_t|\ge 1/2$ after delay. Only the pure mass scalar is extracted. It is crucial to use this same $b$ with every marked pair.

## 2. The scalar extraction that gives an energy

For a paired chiral row $f$ write $f'=\bar f J_{\rm spin}$, $\sigma$ for its chirality and
$$
 L_f(z)= b(z)\int g\,\sigma W_{az}(f,f')\,d\mu .
$$
Use [Source §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) with the [bra correction](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md). This uses the ket before physical source scaling. In particular the signed complete pair has the **positive** orientation, even though the ordered atom in [the path proof](PROOF.md) has a minus sign. The word at zero is evaluated before division. By [charge equivariance §1](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md), on the stated trivial-center support the index is a multiple of four and the unmarked charge is zero modulo four. This pair alone has charge two modulo four. Hence $L_f(0)=0$. This uses the index input, including on singular fields. The finite partition lemma in isolation makes no such assumption.

If the absolute positive-order Taylor sum of $L_f$ at radius $R$ is at most $MR$, then
$$
 |L_f(t/a)|\le (t/a) M,\qquad
 a\int g p_t\|fK_t\|^2\,d\mu \le 2M Z_t .
$$
The first inequality uses $(t/(aR))^j\le t/(aR)$ for every $j\ge1$. For the second, $\sigma W_t(f,f')=t p_t\|fK_t\|^2$ by the massive diagonal identity. The $t$ cancels exactly. See [Series](SeaChiral/Series.lean), [Signed](SeaChiral/Signed.lean) and [Line](SeaChiral/Line.lean). The formal `Residual` only requests a representation at the evaluation point with a bound on the absolute series. The source argument supplies the actual residual Taylor coefficients. It does not require a pointwise Taylor bound on individual histories.

## 3. The physical retained map

Take $f=l B_{s,N}$ for a fixed chiral coordinate at $s$. Interval gives chirality and intertwining of the paired spin frames on each draw. Thus the pair is obtained by a fixed two-coordinate extraction on the retained ket. Read that coefficient and integrate the remaining variables of the pushforward in [Analytic (4)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md). Its constant term vanishes as above. The absolute Taylor version of (4), with the fine integrations **inside** the norm, bounds the sum by $P_N R$. Only integration and this fixed bounded coefficient functional have been applied to the pushforward. Use $M_B=P_N$.

## 4. The signed difference

Take $f=l(B-T)$ with $T=B_{s,u}M_u V_u\cdots V_{N-1}$. Both measured indices carry the signed difference before pairing. We use [Columns §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md) **before** the final complete-line evaluation. In that calculation the two free labels remain in their order with the same choices of gauge, masks and packing. Scalar extractions carrying a measured label stay in the marked estimate. Its norms for the positive mass degrees use the Taylor radius of Analytic, and include the singleton with zero mass degree separately. At $s$ the joined and singleton costs obey
$$
 D_s,\ W_s \le P_N L^{-u/4}.
$$
Choose the specified indices and chirality sign as in Columns §3. Now take the **empty** remaining output coefficient in place of the sum over complete lines. This is a fixed functional of norm one on the stopped coefficient vector. Indeed the two labels have already been substituted on the whole remaining ket. A term reaching the final evaluation has either a common occurrence carrying both labels, or two occurrences each carrying one. Their absolute Taylor costs are bounded by $D_s$ and $W_s^2$, respectively, with the finite terminal root counts and the fixed spin factors absorbed in $P_N$. The other factors have the same bounded absolute evaluation after scalar extraction as in Analytic §3. The convolution of the costs bounds the sum of absolute coefficients since the labels are fixed and the Cauchy product counts all allocations. The empty functional introduces no loss. Thus
$$
 \sum_{j\ge1}|[z^j] L_f| R^j \le P_N L^{-u/4},
 \qquad M_{B-T}=P_N L^{-u/4}/R .
$$
This use of the pre-evaluation estimates matters. Bounding the real quantity $[P_{m,s}(f)]_m$ and then dividing by a vanishing $m$ would lose the required scale.

## 5. Quantifiers and comparison

All integrals at a finite cutoff above exist for the stipulated measurable histories. The columns are uniformly bounded on each finite lattice by Interval (2), the positive inverse at $t$ costs at most $1/t$ there, and the unscaled undivided words have their finite polynomial definition. Sum over the fixed coordinate set after the signed integration. For the discrepancy one can take $\delta=L^{-u/8}R^{-1/2}$ in [Small](SeaChiral/Small.lean), increasing the polynomial $P$ to cover the row counts. It is rapid by Start (2). In particular, at each height use the ordered difference $A(B,B)-A(T,T)=A(B-T,B)+A(T,B-T)$. Move a changed right row to the first slot by skew symmetry using the charge identification. The original projectors respect the skew form and the off-height terms vanish by Source §2, with the zero endpoint following by polynomial continuation. The right counting bound comes from Interval (2). In finite output dimension one can sum over the fixed matrix entries before optimizing a contraction at each height. These operations give the full-height two-slot absolute error bound, with no change to the original incident contacts or the sampling law.

Earlier [Gain (5)](../overlap_adjoint_20261205/overlap_window_gain_dec28.md) and [Comparison (3)–(4)](../overlap_adjoint_20261205/overlap_window_rows_dec28.md) already treat the two-row massless problem in their schedule. [Sharp (2)](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md) treats general fixed words on its positive trajectory. The new conclusions here concern the **whole mass path** of the two-slot atoms down to zero, the two vacuum conventions and the common low-window estimate. The interval $[0,y]$ does not reach $aR/2$ in this regime. The replacement proof controls one pair with scalar spectators bounded in the stated units. It does not multiply separate inverse bounds on different Wick lines.
