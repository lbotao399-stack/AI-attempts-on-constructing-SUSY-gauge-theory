# Lower bounds for both original Ward spin readouts

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Human operator Li Botao. OpenAI Codex, transfer calculation. Input `cd6cbb7a02ae01053dda05293f08af81f223b83f` together with the [full thermal column estimates](forest_current_columns.md). At the original time $t=N/3$ and fixed $K_0>0$, the two original spin readouts satisfy
$$
 \limsup_{N\to\infty}\sup_m\frac{-\log(c_2(t)-|c_1(t)|)}{N\log N}
 \le \begin{cases}20,& |m|\le1/2592,\\
 6,&\max(-1/2592,-3g_N^2/25)\le m\le1/2592,
 \end{cases}\qquad g_N^2=K_0/\log N .                                      \tag{1}
$$
The same lower estimate applies to the smaller of the two spin readouts of every real unit electric–magnetic source combination, using that combination on both sides. The original $\chi=\chi^E+\chi^B$ differs from its unit combination by the fixed source factor $\sqrt2$.

## Both thermal orientations in the commutator witness

For each real self-source keep the original folded spectral coefficients $a_j,b_j$ and energies $E_j\ge0$ at the physical separation, with $b_j\ge|a_j|$. In the notation $h=N/2-t$ of the [source dictionary, (11)–(13)](../../b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md),
$$
 c_2(t)\pm c_1(t)=\sum_{j\ {\rm folded\ transitions}}
 \left[\tfrac{b_j\pm a_j}{2}e^{hE_j}+\tfrac{b_j\mp a_j}{2}e^{-hE_j}\right]
 \ge\sum_{j\ {\rm folded\ transitions}}b_j e^{-|h|E_j}.                 \tag{2}
$$
This includes the equal-energy terms. On a single ordered pair of transfer eigenstates $r,s$, denote their positive eigenvalues by $\lambda_r,\lambda_s$. In the unfolded physical sum with the vertex $Q$ and the original denominator $VZ_N$, the right side of (2) uses the smaller of $\lambda_r^t\lambda_s^{N-t}$ and $\lambda_r^{N-t}\lambda_s^t$. This follows by summing the two orders: the four-component coherent adjoint equates their squared norms for a real self-source. Both the electric and the magnetic mark have this same adjoint law by the [plane-by-plane identity](../../b08_critical_control/signal/full_electric_wronskian_control.md). In particular, every retained contribution to this minimum-weight sum is nonnegative.

In the commutator term with both transfer indices in the $J_1$ enlargement of the unit input energy interval $[b,b+1)$, **both** weights exceed $C_T^N e^{-N(b+J_1+1)}$. Consequently the bound of the [two-arc comparison](../sharper_current_window.md#both-thermal-arcs-in-the-same-interval) also holds with the smaller weight. For the term whose input is exactly $s$, the output has $|Y_r-Y_s|\le J_2+1$; here $Y_r=\log(C_T/\lambda_r)$. Its smaller weight divided by $\lambda_s^N$ is at least $e^{-\max(t,N-t)(J_2+1)}$. The omitted-column estimates do not involve these weights and retain their proved values. On the full cap use $J_1=\lceil 18\log N+12\log\beta\rceil$ and $J_2=\lceil30\log N+12\log\beta\rceil$, with $\beta=4/g_N^2$. The two costs at $t=N/3$ have upper rates $18$ and $20$. In the forest use $J_1=J_2=\lceil6\log N+12\log\beta\rceil$; both costs have upper rate at most $6$.

For the small electric coefficient in the Gram estimate, the original magnetic window has $Y_r-Y_s\le10\log N$ on the full cap, or at most the fixed $\log R$ in the forest. Impose its matching lower bound as well. With $J=10\log N$ or $\log R>0$ respectively, the discarded magnetic squared norm is at most $CVe^{-NJ}$, by swapping $r,s$, using $w_s/w_r=e^{-N(Y_s-Y_r)}$ and the magnetic operator norm $C\sqrt V$. The magnetic norm on the remaining set therefore still exceeds $c\sqrt{V/\beta}$. The full electric norm times the small coefficient is at most $C\sqrt V/\beta$ as in the column proof. On this two-sided window the smaller propagation weight costs at most $e^{\max(t,N-t)J}$ in the denominator. These costs also obey (1). The fixed normalization, overlap counts and inverse witness factors have only polynomial size.

## Centered differences of the individual spin readouts

Each sign in (2) is a positive sum of exponentials and hence has a convex logarithm in $t$. On every real interval $\epsilon N\le u\le(1-\epsilon)N$ the upper bound $c_2(u)\pm c_1(u)\le2c_2(u)\le C_\epsilon V(1+V)^8$ follows from the [thermal norm estimate](../electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current), where $V=N^3$. For $t=N/3$, interpolating from $t$ toward the left endpoint or the right endpoint bounds the ratio of the neighboring readout to the original readout. At $u=t-1$ the upper rate of the logarithm of that ratio in units $\log N$ is at most $20/(1/3-\epsilon)$ on the cap and $6/(1/3-\epsilon)$ on the forest. At $u=t+1$ the corresponding denominators are $2/3-\epsilon$. Taking $N\to\infty$ and then $\epsilon\downarrow0$, the original centered difference $\partial_0^c$ therefore obeys
$$
 \limsup_{N\to\infty}\sup_{m,\,\pm}\frac{1}{\log N}
 \log\!\left(1+\frac{|\partial_0^c(c_2\pm c_1)(N/3)|}{(c_2\pm c_1)(N/3)}\right)
 \le\begin{cases}60,&\text{full cap},\\18,&\text{October forest}.\end{cases}       \tag{3}
$$
Both spin readouts also have the exact product lower bound $(c_2+c_1)(c_2-c_1)\ge c_2(N/2)^2$. Indeed $(\sum b_j\cosh(hE_j))^2-(\sum b_j\sinh(|h|E_j))^2=\sum_{i,j} b_i b_j\cosh[h(E_i-E_j)]\ge(\sum b_j)^2$. For an odd period the midpoint is the real thermal exponent in the spectral sum.

The original normalized determinant and numerator, where $Z_N$ is the signed thermal partition, are respectively
$$
 \frac{\widehat\delta}{Z_N^2}=-\frac{(c_2+c_1)(\tau_1-\tau_2)+(c_2-c_1)(\tau_1+\tau_2)}2,
 \qquad
 \frac P{Z_N^2}=\frac{\partial_0^c(c_2+c_1)(\tau_1-\tau_2)-\partial_0^c(c_2-c_1)(\tau_1+\tau_2)}2.
$$
Here the second equality uses $s_1=\partial_0^c c_2-2\tau_1$, $s_2=\partial_0^c c_1-2\tau_2$. Equations (1) and (3) control the two positive spin normalizers and their two logarithmic centered differences. The remaining signed electric responses $\tau_1-\tau_2$ and $\tau_1+\tau_2$ determine the cancellation in these original polynomials.

## Magnetic contribution to the original centered electric response

On the forest interval let $G_{BB}(t)$ denote the magnetic selfcorrelation in the same normalization as $c_2$. The following bounds hold for all sufficiently large $N$ at $t=N/3$, with some fixed $R>1$ and $c>0$:
$$
  -\partial_0^c G_{BB}(t)\ge c\beta^{-2}R^{-t},\qquad
  \frac{G_{BB}(t-2)+G_{BB}(t+2)-2G_{BB}(t)}4\ge c\beta^{-3}R^{-t}.      \tag{4}
$$
Both bounds also hold with $G_{BB}$ replaced by the selfcorrelation of any real unit mixture $aQ^E+bQ^B$ with $|a|\le V^{-1/2}/\beta$. All constants are uniform over this set.

Indeed give an ordered pair $r,s$ the equal-time mass $\sum_\alpha w_s|\langle r|Q_\alpha|s\rangle|^2$, where $Q_\alpha$ is this mixture and $w_s=\lambda_s^N/Z_N$. By the forest magnetic window and the two-sided truncation after (2), the region $|\log(\lambda_r/\lambda_s)|\le\log R$ has equal-time mass at least $cV/\beta$. The [October separated-source estimate at the flat forest threshold](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md) applies to two odd local fine rows, including bounded original clover coefficients, on the bare input. The distance from a sink at $t=N/3$ to the source is at least $t-O(1)$. The spatial and spin sums cost only a polynomial. Thus each of the four electric/magnetic pair amplitudes, and hence the physical positive selfcorrelation of every such mixture, is at most $C N^p e^{-c_0 N/\beta}$ for some $p,c_0>0$. [Bare-input statement and proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_separated_sources.md)

Choose $0<\eta<3c_0/2$. At $|\log(\lambda_r/\lambda_s)|<\eta/\beta$ each equal-time weight contributes at least $V^{-1}e^{-t \eta/\beta}$ times itself to the positive selfcorrelation. Their total equal-time mass is at most $CVN^p e^{-c_0N/(2\beta)}$. Removing these pairs leaves equal-time mass at least $cV/\beta$ on
$$
 \eta/\beta\le|\log(\lambda_r/\lambda_s)|\le\log R.
$$
The band is invariant under reversal of a pair, and restoring the directed propagation at time $t$ costs at most $R^t$. Its contribution to the physical selfcorrelation exceeds $c\beta^{-1}R^{-t}$. In the folded sum for minus the first centered difference every band term gains the positive factor $\sinh(E_j)\tanh[(N/2-t)E_j]\ge c/\beta$ eventually. In the squared centered-difference form each gains $\sinh^2(E_j)\ge c/\beta^2$. All terms outside the band are nonnegative in these two folded sums. This proves (4). It bounds the actual magnetic term in the [identity for $2\tau_1$](../../b08_running_mass_20261128/inputs/electric_magnetic_derivative_gram.md); the electric term and the complete-current term in that identity have their own signs.

At $K_0=1$ the sign and relative magnitude of each quantity in (4) survive a sublinear center-area restriction. For $k\ge L N/\log N$ the [rooted disagreement count](../sparse_center_current.md) is at most $[C_LN^{1/2}(\log N)^{1/6}]^k$. The forest tilt therefore gives, in units of the original signed vacuum, an upper logarithmic error rate $-7L/2$ on speed $N$ for a fixed cofactor and for the vacuum. This follows by taking each fixed tilt fraction $\gamma<1$ first, summing its geometric tail at large $N$, and then taking $\gamma\uparrow1$. Polynomial spatial sums and the restricted signed normalization preserve the rate. The first centered difference in (4) uses $t-1,t+1$, and the squared centered difference uses $t-2,t,t+2$. Each of these five time readouts has bounded local clovers and one complementary Pfaffian. Relative to either positive quantity in (4) their combined upper error rate is at most $(\log R)/3-7L/2$. Thus a total area cap $\lceil L N/\log N\rceil$ with $7L/2>(\log R)/3$ suffices. The universal choice $\lceil N/\sqrt{\log N}\rceil$ gives upper relative log rate $-\infty$ on speed $N$ by comparison with every fixed $L$. On the retained event the original magnetic centered first difference is consequently negative for all sufficiently large cutoffs.
