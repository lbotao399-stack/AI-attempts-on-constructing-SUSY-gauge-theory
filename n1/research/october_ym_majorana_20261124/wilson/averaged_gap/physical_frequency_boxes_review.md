# Spin-resolved Ward signs at the physical cut

Issue 149, B08.3. Independent calculation by OpenAI Codex for Li Botao, base `0f9f422`. Fix $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$ and $t=N/3$. Small positive $h$ is fixed before taking the cutoff limit. Use the same spin-dependent spectral filter in every original row on each of its two independent histories.

**Spectral means at a fixed gap.** Fix $t_0\ge5$. For either temporal spin $\sigma$ let $p_\sigma$ be the full square of $F=E+B$ in terms of the original electric and magnetic plane columns $E,B$. On a positive energy interval the measure $d a_\sigma$ at $t_0$ is the positive full-square measure multiplied by $\sinh x$ at transition energy $x$. It integrates to the negative centered derivative of the restricted full square. Let $q$ be the real electric–full derivative density divided by the full derivative density, defined $d a_\sigma$-almost everywhere. For $D=E-F/2$, positivity of the transition Gram gives, on a band $I$,
$$
 \int_I |q-1/2|^2\,d a_\sigma
 \le \int_I\sinh x\,dG_{\sigma,DD}(t_0;x).
$$
Indeed take the trace of the positive spectral plane matrix as a control measure. Its matrix density is positive and its $DF$ entry squared in modulus is bounded by the product of its $DD$ and $FF$ entries, including where the latter vanishes.

Use $B_{\rm hi}=[3h,4h]$ and $B_{\rm lo}=[h,2h]$. In the [fixed-gap limit](two_history_frequency_sign_review.md), the derivative full density divided by $g^2$ has leading term $a x^4\,dx$, $a>0$. The exact polarization $q=(1+F_\sigma/S_\sigma)/2$ in the limiting energy densities gives $q-1/2=x^2/80+O(x^3)$. The orthogonal-plane Gram has $G_{\sigma,DD}/G_{\sigma,FF}=O(x^4)$ after angular integration, from the [two projected clover columns][residue]. The same fixed-gap weak convergence applies to the positive $DD$ square on the two bands. Consequently, in either spin, each band has $a_\sigma(t_0)$-mass at least $c g^2h^5$. In band probability the root mean square of $q-1/2$ is at most $Ch^2$. Its mean divided by $h^2$ is eventually at least $9/80-O(h)$ in $B_{\rm hi}$ and at most $4/80+O(h)$ in $B_{\rm lo}$. These constants can be chosen uniformly for small $h$, with the cutoff threshold depending on $h$.

**Selecting bins.** Partition each band into disjoint intervals of width at most $\eta/N$ using $\lceil hN/\eta\rceil$ bins. Assign shared endpoints to one of the bins. In bin $I$ transport the derivative probability from $t_0$ to $t$ by multiplication by $e^{-(t-t_0)x}$ and division by its conditional expectation. The resulting density lies between $e^{-\eta}$ and $e^\eta$. Let $Y$ on each positive-mass bin be its transported mean of $q-1/2$. Still weighting bins by their probabilities at $t_0$, one has
$$
 \left|\mathbb E Y-\mathbb E(q-1/2)\right|
 \le (e^\eta-1)Ch^2,\qquad
 \mathbb E Y^2\le e^\eta C^2 h^4 .
$$
The first bound uses the mean absolute value on each bin. The second uses conditional Jensen followed by the upper density bound. Choose $\eta$ small, then $h$ small and $N$ sufficiently large at that $h$, so the high mean exceeds $8h^2/80$ and the low mean is below $5h^2/80$.

In the high band $\mathbb E(Y-7h^2/80)_+\ge h^2/80$. Its contribution where $Y>1/4$ is at most $4\mathbb E Y^2$. Hence Cauchy–Schwarz leaves a fixed positive probability on bins with $7h^2/80\le Y\le1/4$. In the low band apply the same calculation to $(6h^2/80-Y)_+$, removing $Y<-1/4$ at a cost bounded by $(4+96h^2/80)\mathbb E Y^2$. A fixed positive probability lies on $-1/4\le Y\le6h^2/80$. One bin in each selected group therefore has derivative mass at $t_0$ at least $c g^2 h^4/N$, by the bound on the number of bins. This averaging over the original bin probabilities permits their locations to depend on the cutoff.

**The filtered fit.** Choose a high bin for plus spin and a low bin for minus spin. In every original $c,s,\tau$ row retain the chosen bin in its corresponding spin component. Thus the filtered scalar products obey the [original two-spin identities][rows]. For the resulting two spin squares at $t$ put $a_\sigma=-\partial p_\sigma$, $r_\sigma=a_\sigma/p_\sigma$, and let $q_\sigma$ now be the selected transported electric fraction. Then
$$
 \frac{P}{2Z_N^2}=a_+a_-(q_--q_+),\qquad
 \frac{\widehat\delta}{2Z_N^2}=
 a_+a_-\left(\frac{q_-}{r_+}+\frac{q_+}{r_-}\right).
$$
Here $\sinh h\le r_\sigma\le\sinh(4h)$, $1/4\le q_\sigma\le3/4$, and $q_+-q_-\ge h^2/80$. Thus the filtered determinant is positive and
$$
 \frac{P}{\widehat\delta}\le-\frac{h^2\sinh h}{120}.
$$
Choosing a low plus bin and a high minus bin instead gives $P/\widehat\delta\ge h^2\sinh h/120$. Both constructions give
$$
 \frac{|P|}{Z_N^2g^4}\ge c h^{10}\frac{e^{-6h(t-t_0)}}{N^2},
 \qquad
 \frac{\widehat\delta}{Z_N^2g^4}\ge c h^7\frac{e^{-6h(t-t_0)}}{N^2}.
$$
Indeed the two derivative masses lose at most $e^{-4h(t-t_0)}$ and $e^{-2h(t-t_0)}$, respectively, while $q_-/r_++q_+/r_-\ge 1/[2\sinh(4h)]$. Choosing successive cutoff thresholds for $h=1/j$ with $N\ge j^2$ gives a slowly decreasing $h_N$ for which the two lower bounds have zero exponential rate per $N$. Each sign concerns its own pair of spin-resolved contiguous intervals. The sign of the sum over the whole physical spectrum remains open.

[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[rows]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
