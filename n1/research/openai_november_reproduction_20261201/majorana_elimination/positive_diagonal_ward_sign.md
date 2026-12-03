# Negative Ward signal from eight positive diagonal current readings

Wilson–Majorana B08.3.3, [Issue 107][issue], input [81d22100][input]. Use the original [physical electric and magnetic transfer matrices][transfer] and the November [comparison of marked readings in their own vacuum][su5]. The mass, all links and both physical histories are those of the [three-reading sign theorem][three]. Here the input consists of diagonal matrix elements of the two unmixed currents.

Use $G_+(t)$ and the entrywise conjugate of $G_-(t)$ in the common electric–magnetic basis. For each spin $\sigma$, write $e_\sigma,b_\sigma,x_\sigma$ for the centered time derivatives at $t$ of its electric diagonal, magnetic diagonal, and real electric–magnetic cross entry, respectively. The physical Ward identity in [the original spin ordering][spin] expands to
$$
 \frac{P}{2Z_m^2}=b_+ e_--b_- e_+
 +(e_--b_-)x_+ +(b_+-e_+)x_- .
 \tag{1}
$$
Indeed the full spin slope is $e_\sigma+b_\sigma+2x_\sigma$ and the electric–full slope is $e_\sigma+x_\sigma$. The two quadratic cross terms cancel in their determinant.

At the two neighboring cuts $t+j$, $j=-1,1$, the [physical selfcorrelations][transfer] $G_{\sigma,EE}(t+j),G_{\sigma,BB}(t+j)$ are nonnegative. Positivity of the two by two Gram gives
$$
 |x_\sigma|\le \frac12\sum_{\substack{j\in\{-1,1\}\\\mathrm{neighboring\ clocks}}}
      \sqrt{G_{\sigma,EE}(t+j)\,G_{\sigma,BB}(t+j)} .
 \tag{2}
$$
Use (2) multiplied by $|e_--b_-|$ for the positive spin and by $|b_+-e_+|$ for the negative spin in (1). Adding both radii to $b_+e_--b_-e_+$ gives an upper bound for the original signed numerator divided by $2Z_m^2$. All eight inputs are positive-form readings. A negative upper endpoint suffices at either sign of the Ward denominator.

For an explicit tolerance suppose the positive-spin magnetic diagonal is at most $\epsilon^2$ times its electric diagonal at both neighboring clocks, and the negative-spin electric diagonal is at most $\epsilon^2$ times its magnetic diagonal there. Let $A$ be the mean of the two positive-spin electric diagonals and $B$ the mean of the two negative-spin magnetic diagonals. Suppose $A,B>0$, $-e_+\ge\eta A$, $-b_-\ge\eta B$, $0<\eta\le1$. Then
$$
 |x_+|\le\epsilon A,\quad |x_-|\le\epsilon B,\quad
 |b_+|\le\epsilon^2 A,\quad |e_-|\le\epsilon^2 B .
$$
Substitution in (1) gives the cutoff-explicit bound
$$
 \frac{P}{2Z_m^2 e_+ b_-}
 \le -1+\frac{2\epsilon}{\eta}+
             \frac{2\epsilon^3+\epsilon^4}{\eta^2}
 \le -\frac{119}{256}\qquad (0\le\epsilon\le\eta/4).                \tag{3}
$$
The last inequality uses $1/2+1/32+1/256=137/256$.

The [complete free Wilson–Maxwell comparison][free] satisfies (3) at each fixed $m=-d$, $0<d\le1/2592$, and all sufficiently large admitted periods. Its nonleading diagonals at the two neighbors are at most $C_d/N^2$ times the corresponding leading ones. For each leading diagonal the average of the two neighboring readings divided by its central reading tends to $\cosh[-\log(1-d)]$. Its negative centered slope in the same units tends to $\sinh[-\log(1-d)]$. In the pole formula these two factors on a thermal arc are $\cosh(E_{\rm f}\pm\omega)$ and $\sinh(E_{\rm f}\pm\omega)$; on each fixed spatial mode they have the stated limits, with the summable majorant in the cited calculation. The zero-spatial electric term has both factors exactly on the forward arc. Thus one may use $\eta=\tfrac12\tanh[-\log(1-d)]$ eventually. Uniform interacting control of these eight readings remains a supplier.

## Test on the archived running-mass fields

In the [thermal-seam archive][archive], take the original probe origin zero and the negative running valence mass specified there. The old cold and hot Wilson backgrounds give the following outward bounds for a single required magnetic diagonal at the earlier clock:
$$
\begin{array}{c|c|r|r}
 N &\sigma &10^{12}G_{\sigma,BB}(t-1)\ \mathrm{cold}
           &10^{12}G_{\sigma,BB}(t-1)\ \mathrm{hot}\\\hline
45 &- &[-5124,-5111]&[-510343,-510331]\\
48 &+ &[-56313,-56295]&[-56904,-56887].
\end{array}
$$
Every convex mixture of the two stored readings at each of these periods has a strictly negative value in that coordinate. Its deviation from the corresponding unrestricted positive reading is at least $5111/10^{12}$ at period 45 and $56295/10^{12}$ at period 48. These fields, masses and fixed origins differ from the all-origin RHMC calibration at period 36. The [exact interval replay][replay] checks the signs and bounds against the archived solver output.

Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer transfer_review checked the native expansion (1), the neighboring-clock positivity bound and the scope of the sign test.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/81d22100b304db9bef64497cbdbdd2245e2f81ef
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[three]: three_readings_negative_ward_signal.md
[free]: finite_thermal_negative_ward.md
[archive]: cluster_seams.md
[replay]: check_matched_seams.py
