# A sign test inside the physical bare-mass cap with polynomial comparison errors

Wilson–Majorana B08.3.3, [issue 107][issue], input a7db6656. The November massive-QCD [transported marker][qcd] and chiral SU(5) [normalized marked reading][chiral] use the same density at all insertion times. Take $m=-d$ at fixed $0<d\le1/2592$, $\beta=4\log N/K$ at fixed $K>0$, and the prescribed separation $t=N/3$. All estimates on the interacting readings below are explicit hypotheses. The comparison is with the compact ordered reference, including its constant-curvature covariance.

## The two clover norms in the compact reference

Write $j=t-1$ and $M=-\log(1-d)>0$. For each of the two temporal spin projections let the dominant diagonal $D$ be $G_{+,EE}$ or $G_{-,BB}$ and the other diagonal $U$ be $G_{+,BB}$ or $G_{-,EE}$, respectively. These are the [electric and magnetic diagonal norms](positive_diagonal_ward_sign.md) in the full signed thermal law. Use the superscript $(0)$ on their compact reference values. In the units with the normalized spatial momentum sum, there are strictly positive constants depending on $d$ such that, for either spin and integer clock $N/4\le l\le5N/12$,
$$
 c_d N^{-4}e^{-Ml}\le D^{(0)}(l)\le C_d N^{-4}e^{-Ml},
 \qquad 0\le U^{(0)}(l)\le C_d N^{-6}e^{-Ml}.                       \tag{1}
$$
A common clock-independent factor in source units cancels in the ratios below.

For nonzero spatial momentum $k$ the [pole calculation](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode) gives fermion energy $E_{\rm f}\ge M$ and photon energy $\omega\ge c|k|$. Each reflected same-type clover numerator divided by $2\sinh\omega$ is bounded by $C|k|$, and the wrong forward spin has the extra factor $1+x\le C_d|k|^2$. This holds on the entire momentum cube by boundedness away from the origin. For each spatial integer mode $i\ne0$ in the centered Brillouin cube, $k=2\pi i/N$ and both photon images divided by $1-e^{-N\omega}$ cost at most $C e^{-c'|i|}$ on this clock interval. The forward contributions to the normalized sum pay respectively
$$
 N^{-3}e^{-Ml}
 \sum_{\substack{i\ne0\\\mathrm{spatial\ modes}}}
          C_d\, (|i|/N)^a e^{-c'|i|},\qquad a=1,\ 3 .
$$
The reverse fermion carries the extra factor $e^{-M(N-2l)}\le e^{-MN/6}$, which pays the two powers of $N$ even without a wrong-spin factor. At zero spatial momentum the [compact covariance](fixed_period_compact_ward_sign.md#compact-leading-amplitudes) supplies the forward fraction $2/3$ for the electric dominant and $1/3$ for the magnetic dominant. Their common unaveraged forward factor is $3(1-d)^{l-1}/[N(1+(1-d)^N)]$; the remaining diagonals there use the reverse arc. With the spatial factor $N^{-3}$ these are positive lower bounds in (1), and all nonzero same-type contributions are nonnegative.

## Six diagonal readings suffice for the sign

Choose $h=\lceil c\log N\rceil$ with $c>1/M$. At clocks $j,j+2h$ suppose that for each spin there is one scale $a_\sigma>0$, common to both times and polarizations, and a distortion $1\le u_N=o(N)$. Require the dominant comparison at both clocks and the minority upper bound at $j$ only:
$$
 a_\sigma D^{(0)}(l)/u_N\le D(l)\le a_\sigma u_N D^{(0)}(l),
 \qquad U(l)\le a_\sigma u_N U^{(0)}(l).                            \tag{2}
$$
There is no lower comparison for the minority clover. The two scales may vary independently with $N$. For $u_N=N^\eta$, $0\le\eta<1$, it suffices to choose $c>\eta/M$ with $c>0$.

In either spin, put $A=D(j)$. The positive transfer spectral measure gives log convexity, hence
$$
 \frac{D(j+2)}{A}\le
 \left(\frac{D(j+2h)}{A}\right)^{1/h}
 \le (C_d u_N^2 e^{-2Mh})^{1/h}.
$$
The limsup is at most $q=\exp(-2M+2/c)<1$ using $u_N=o(N)$, or $q=\exp(-2M+2\eta/c)$ for the specified power. At $j$ the minority ratio is at most $C_d u_N^2/N^2$. To bound it at $j+2$, [opposite-spin adjunction][adjoint] gives $U_\sigma(l)=D_{-\sigma}(N-l)$ for the same unmixed clover. For large $N$, the interval $[j,j+2h]$ lies before $[N-j-2,N-j]$. Convexity of $\log D_{-\sigma}$ therefore gives
$$
 \frac{U_\sigma(j+2)}{U_\sigma(j)}
 \le \left[\frac{D_{-\sigma}(j)}{D_{-\sigma}(j+2h)}\right]^{1/h}
 \le (C_d u_N^2 e^{2Mh})^{1/h}.
$$
This factor stays bounded. A positive dominant moment in that opposite spin gives positive moments at all separated clocks by the same nonnegative spectral measure. In particular the minority norms at $j$ and $j+2$ are $o(A)$. The absolute mixed electric–magnetic readings there are $o(A)$ by the positive two-source Gram inequality.

Write $p_\sigma$ for the full norm and $Q_\sigma$ for its electric–full real mixed reading. In the positive spin $Q_+=D+o(A)$ at both clocks. In the negative spin $p_--Q_-=D+o(A)$. The complementary two readings $p_+-Q_+$ and $Q_-$ are $o(A)$ in their respective spin units. With $\partial$ the centered difference at $t$ and $P$ the [vacuum-normalized two-history numerator](finite_thermal_negative_ward.md), its identity
$$
 P=2\{\partial(p_+-Q_+)\,\partial Q_-
                -\partial(p_--Q_-)\,\partial Q_+\}
$$
therefore gives
$$
 \liminf_{3\mid N,\ N\to\infty}\frac{-P}{G_{+,EE}(j)\,G_{-,BB}(j)}
            \ge (1-q)^2/2>0.                                        \tag{3}
$$
In particular the hypothesis admits upper distortions $u_N=N/\sqrt{\log N}$ at all sufficiently large cutoffs. Verifying (2) for the actual gauge-integrated readings on one running family and treating the finite prefix remain open. At $N=36$ the [ordered compact numerator](fixed_period_compact_ward_sign.md) is positive throughout the cap at sufficiently weak coupling.

## The Ward denominator and mass from eight diagonal readings

Fix $m=-d$ with $0<d\le1/2592$ and $M=-\log(1-d)$. Let $j=t-1$ and choose an integer $H\to\infty$ with $j-H,j+H$ in the bulk interval above. At each spin read its dominant diagonal at $j-H,j,j+H$, and its minority diagonal at $j$. Write $D_\sigma$ and $U_\sigma$ for these dominant and minority norms. All eight readings use the original sources and signed vacuum. In the following ratios $D_\sigma(j)>0$.

The sufficient conditions in each spin are
$$
 \frac1H\log\frac{D_\sigma(j)}{D_\sigma(j-H)}\longrightarrow-M,
 \qquad
 \frac1H\log\frac{D_\sigma(j+H)}{D_\sigma(j)}\longrightarrow-M,
 \qquad
 \frac{U_\sigma(j)}{D_\sigma(j)}\longrightarrow0.   \tag{*}
$$
For $l=1,2$, convexity of the logarithm of a positive transfer diagonal gives
$$
 \left[\frac{D_\sigma(j)}{D_\sigma(j-H)}\right]^{l/H}
 \le \frac{D_\sigma(j+l)}{D_\sigma(j)}
 \le\left[\frac{D_\sigma(j+H)}{D_\sigma(j)}\right]^{l/H}.
$$
The two endpoint bounds tend to $e^{-lM}$. For the same unmixed source, thermal adjunction gives $U_\sigma(l)=D_{-\sigma}(N-l)$: the opposite temporal spin has this source as its dominant one. A zero diagonal at an interior clock would annihilate the positive spectral measure there and its reflection, contradicting the positive opposite-spin dominant reading. Apply monotonicity of the secants of $\log U_\sigma$ to the disjoint intervals $[j,j+l]$ and $[N-j,N-j+H]$. This gives
$$
 \frac{U_\sigma(j+l)}{U_\sigma(j)}
 \le \left[\frac{U_\sigma(N-j+H)}{U_\sigma(N-j)}\right]^{l/H}
 = \left[\frac{D_{-\sigma}(j-H)}{D_{-\sigma}(j)}\right]^{l/H}
 \longrightarrow e^{lM}
 \quad\text{for the upper bound}.
$$
Thus $U_\sigma(j+l)/D_\sigma(j)\to0$. The common positive normalization in the opposite spin cancels from the last ratio. [Original opposite-spin transfer identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure)
At $j,j+1,j+2$ the absolute mixed Gram entry is at most $\sqrt{D_\sigma U_\sigma}$, hence is $o(D_\sigma(j))$. The full source is electric plus magnetic, the mixed reading $Q_\sigma$ is the real electric–full pairing, and the electric diagonal dominates in spin $+$ only. Consequently, at each $l=0,1,2$,
$$
 \frac{p_\sigma(j+l)}{D_\sigma(j)}\longrightarrow e^{-lM},
 \qquad
 \frac{Q_+(j+l)}{D_+(j)}\longrightarrow e^{-lM},\qquad
 \frac{Q_-(j+l)}{D_-(j)}\longrightarrow0 .
$$
The original centered difference at $t=j+1$ therefore gives
$$
 \frac{\partial p_\sigma}{p_\sigma}\longrightarrow-\sinh M,\qquad
 \frac{\partial Q_+}{p_+}\longrightarrow-\sinh M,\qquad
 \frac{\partial Q_-}{p_-}\longrightarrow0 .
$$
The original two-spin identity now yields
$$
 \frac{\widehat\delta}{2p_+p_-}\longrightarrow\sinh M>0,\qquad
 \frac{P}{2p_+p_-}\longrightarrow-\sinh^2 M,\qquad
 \frac{P}{\widehat\delta}\longrightarrow-\sinh M .
$$
All ratios at different clocks were taken inside one spin, and the factors $p_+p_-$ cancel between the independent histories. This proves eventual positive denominator and negative numerator under (*). An absolute polynomial floor for the unnormalized-in-spin determinant would also require lower bounds on $p_+p_-$.

Under (2) at the relevant dominant and minority times, the two log-rate errors are bounded by $(2\log u_N+C_d)/H$. The minority ratio at $j$ is bounded by $C_d(u_N/N)^2$. The opposite-spin secant in (*) bounds the ratios at $j+1,j+2$ by the same order. For $u_N=o(N)$ and $\log N/H\to0$ the three ratios in the preceding display therefore have errors bounded by
$$
 C_d\left(\frac{1+\log u_N}{H}+\frac{u_N}{N}\right).
$$
Indeed the dominant bounds exponentiate at $l=1,2$ and the square root of the minority norm bounds each mixed term. The limiting denominator divided by $2p_+p_-$ is positive, so division preserves this error bound at fixed $d$. One choice is $H=\lfloor N/16\rfloor$, for which both exterior clocks lie in the bulk of (1) eventually. At $d=1/2592$ the limiting mass under these eight comparisons is exactly
$$
 -\sinh M=-\frac{5183}{2\cdot2591\cdot2592}.
$$
The finite prefix and the actual diagonal comparisons at one common interacting coupling are still required for B08.3.3. The [auxiliary face $m=-1/2$](ward_two_clock_diagonal_endpoint.md) has a separate compact certificate.

## Running masses on the same family

The constants in (1) can be tracked down to $d=0$ from the negative side. Use the [exact pole notation](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode) $A=1-d+\sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)$ and $x=(A-\cosh E_{\rm f})/\sinh E_{\rm f}$. For $|k|\le d/2$ one has $A<1$ and $x\le0$; thus
$$
 1+x\le1-x^2
 =\frac{\sum_{i\;\mathrm{spatial\ axes}}\sin^2k_i}{\sinh^2 E_{\rm f}}
 \le |k|^2/d^2.
$$
Here $\sinh E_{\rm f}\ge\sinh M\ge d$. Elsewhere $1+x\le2\le8|k|^2/d^2$. The other pole factors in the diagonal include $A^{-1}$ and $(1+e^{-NE_{\rm f}})^{-1}$, both uniformly bounded on the cap. The coefficient of the dominant zero-momentum forward term stays bounded below. At a bulk clock the reverse factor $e^{-MN/6}$ is bounded by $C/(Nd)^2$ because $M\ge d$. Repeating the spatial sum in (1) now yields, uniformly on the whole negative cap,
$$
 cN^{-4}e^{-Ml}\le D^{(0)}(l)\le CN^{-4}e^{-Ml},\qquad
 U^{(0)}(l)\le CN^{-4}e^{-Ml}/(Nd)^2.                              \tag{4}
$$

Take the eight comparisons above with a varying $d=d_N>0$ and denote their error bound by
$$
 \epsilon_N=\frac{1+\log u_N}{H}+\frac{u_N}{N d_N}.
$$
If $\epsilon_N/d_N\to0$, the three normalized diagonal readings at $j,j+1,j+2$ have absolute errors at most $C\epsilon_N$ about their leading values. Those leading full and dominant readings are uniformly bounded below in early-dominant units. Substitution into the two centered differences and then into the determinant gives
$$
 \frac{\widehat\delta}{2p_+p_-}=\sinh M+O(\epsilon_N),\qquad
 \frac{P}{2p_+p_-}=-\sinh^2 M+O(d_N\epsilon_N+\epsilon_N^2),\qquad
 \frac{P}{\widehat\delta}=-\sinh M+O(\epsilon_N).
$$
The second error has the additional $d_N$ because both factors of each product are derivatives of order at most $C(d_N+\epsilon_N)$. At $d_N=b/\beta$, $b>0$ fixed, $H=\lfloor N/16\rfloor$, $u_N=N^\eta$ with $0\le\eta<1$, the error divided by $d_N$ tends to zero. Hence (2) at the eight readings implies $\beta P/\widehat\delta\to-b$ for this actual signed family. No ordered limit in $K$ was used.

There is an unconditional obstruction to using the compact reference in absolute units. At $m=-b/\beta$ fix $0<b<b_{\rm pole}/2$ and a bulk clock $l$. The [all-period signed matching bound](all_period_subpole_conditional_boxes.md#matching-distances-and-the-odd-transfer-spectrum) gives
$$
 0\le D(l)\le N^C e^{-\alpha(l-C)},\qquad
 e^\alpha=1+(c_*-b)/\beta,\qquad 2b<c_*<b_{\rm pole}.
$$
Indeed a diagonal expands into bounded clover coefficients and a polynomial number of two-coordinate readings. Each term joins the two time slabs at distance at least $l-C$ on the periodic torus. Dividing by (4) and using $\beta M\to b$, $\beta\alpha\to c_*-b$ and $\beta\log N/l\to0$, then taking $c_*$ up to $b_{\rm pole}$, gives in either spin
$$
 \limsup_{N\to\infty}\frac{\beta}{l}
          \log\frac{D(l)}{D^{(0)}(l)}
       \le -(b_{\rm pole}-2b)<0.                                    \tag{5}
$$
A zero actual diagonal obeys (5) with log value $-\infty$. In particular, a lower comparison by any inverse power of $N$ in common physical units fails throughout this interval. The scale $a_\sigma$ in (2) would have to absorb the exponential loss. Equations (3) and (5) use respectively within-spin ratios and absolute amplitudes. The [midpoint estimate](subpole_midpoint_current_rates.md) supplies an unconditional decay rate at shorter separations and a four-reading criterion in absolute units at the physical separation.

Human operator Li Botao. OpenAI Codex derived the cap comparison, its running-mass estimate and the absolute obstruction. Internal OpenAI Codex collaborator scope_review checked the signs and supplied the two-sided convexity argument. Internal OpenAI Codex collaborator ward_review used opposite-spin adjunction to remove the later minority measurements.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[adjoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
