# Independent review of the complete-current propagation bound

Signed by OpenAI Codex, scientific scope reviewer for issue 149, 29 November 2026. I checked the local plaquette commutator and its use in the complete physical selfcorrelation on the original signed mass cap. Write $V=N^3$, $\beta=4\log N/K_0$ at fixed $K_0>0$, and $J=\lceil200\log N\rceil$. The directed estimate followed by the physical adjoint symmetry gives
$$
 c_2(N/3)\ge \frac{c}{V\beta^6}\exp[-3NJ]
$$
uniformly in $|m|\le1/2592$ at sufficiently large $3\mid N$. [Complete proof](complete_commutator_propagation.md)

**Original insertion.** In the potential-centered representation $T=M_g K M_g$ the complete two-step mark is $TQ_\alpha T$, with $Q_\alpha$ the original middle differential expression multiplied by $M_g^{-1}$ on both sides. There are four spinor rows $\alpha$. The multiplication $f=\operatorname{tr}_{\mathbf2}U_p/2$ on one fine spatial plaquette commutes with $M_g$ and the magnetic term. Each electric anticommutator contributes precisely twice its ordered multiplication coefficient times $D_i^j f$ upon commuting with $f$. The outgoing-left and incoming-right derivatives give eight squared incidence norms $(1-f^2)/4$. The complete four-row CAR contact consequently lies between $16(1-f^2)/[(7+m)\beta^2]$ and $16(1-f^2)/[(1+m)\beta^2]$. The unmarked thermal one-plaquette expectation of $1-f^2$ is bounded below by $c/\beta$ using the magnetic clover small-ball bound in this same vacuum state, and is bounded above by $2\mathbb E(1-f)$. The localized test $A_\alpha$ keeps the exact upper rows and uses the lower annihilator coefficient divided by 17 in the specified conjugated basis. The relative error $q=\sqrt{1-2591/(2592\cdot17)}<1$ gives
$$
 \operatorname{Re}\sum_{\alpha\ {\rm spinors}}\operatorname{Tr}
 (\rho A_\alpha^\dagger[Q_\alpha,f])\ge c\beta^{-3},
 \qquad \rho=T^N/\operatorname{Tr}_{\rm phys}T^N .
$$
Here the magnetic proof's four-row estimate applies with the eight real color derivatives as the rows. The spin adjoint signs introduced by $\gamma_0\gamma_i$ cancel in the contact. The witness concerns $[Q_\alpha,f]$ inside the original two transfer factors. [Commutator, incidences and comparison](electric_commutator_window.md) · [Exact original electric anticommutator, (5)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md)

**Graph norms and both energy directions.** Let $Y=\log(C_T/T)$ with $C_T=e^{40V}\lambda_0^{3V}$, where $\lambda_0$ is the one-link Haar integral. Conjugate both the transfer and the source into the kinetic presentation by the original polar unitary. All intermediate Haar derivatives must use the full kinematic transfer. Its relative derivative form is bounded by $C(1+\beta)$ by differentiating $vF_m^{\rm can}$ inside the kinetic sandwich. On a whole unit $Y$-interval $[j,j+1)$, the original comparison of the inverse kinetic convolution with the inverse transfer bounds each Haar derivative norm by $C(1+\beta+j)$. For $S=T_{\rm kin}$, $w=S^{-1/2}u$ in this interval and $X=\|S^{1/2}Dw\|$, the identity $S D w=D S w-[D,S]w$ gives
$$
 X^2\le C(1+\beta+j)^2\|w\|\|S w\|+
 C(1+\beta)X\|u\|,\qquad
 \|w\|\|S w\|\le\sqrt e\,\|u\|^2 .
$$
This controls the complete interval including arbitrary superpositions and charged outputs. Moving $D$ onto the bra or ket of the two anticommutator terms leaves the bounded ordered coherent insertion. Cauchy–Schwarz over the unit intervals gives the physical current form bound (6) of the complete proof with an overall $CV$ and two powers of $1+Y$ on one side.

For each $g=f,A_\alpha,fA_\alpha$, the conjugated multiplier $M_g^{-1}gM_g$ has finite word degree at most eight. On a physical transfer eigenstate $s$ of eigenvalue $\lambda_s$ its kinetic inverse-domain estimate is $\sum_r|g_{rs}|^2 e^{Y_r-Y_s}\le C(1+Y_s)^8$. Positive thermal weights $w_s=\lambda_s^N/Z_N$ satisfy $\mathbb E(1+Y_s)^k\le C_k(1+V)^k$ at each fixed $k$. In the tail $Y_r-Y_s\ge J$ reserve $e^{-J/2}$ from the inverse estimate, paying $(1+Y_r)^4$ from its other half. In the tail $Y_s-Y_r\ge J$ use $w_s/w_r=e^{-N(Y_s-Y_r)}$ and $\sum_s|g_{rs}|^2\le\|g^\dagger\|^2$. The summed squared graph error is at most $C(1+V)^{12}e^{-J/2}$. Neither tail requires an inverse-domain estimate for $g^\dagger$. For each $s$, finite transfer projections of $g|s\rangle$ converge in the $T^{-1/2}$ graph norm because the directed moment is finite. Since $T^{1/2}=M_g K^{1/2}U$ smooths at fixed volume, where $U$ is the polar unitary, these projections also converge in the original first-order differential form. This justifies the matrix-element use of $Q_\alpha$ on the test vectors. [Finite-word domain and two representations](magnetic_spectral_window.md)

**Physical time.** For the input interval $\Pi_i=1_{[iJ,(i+1)J)}(Y)$ let $P_i$ contain it and its two neighboring intervals. Truncating both terms $\langle A_\alpha s,Q_\alpha f s\rangle-\langle fA_\alpha s,Q_\alpha s\rangle$ costs $C(1+V)^{13}e^{-J/4}=O(N^{-11})$. On each shell $P_i f\Pi_i\rho\Pi_i f P_i\le e^{2NJ}\|f\|^2P_i\rho P_i$. Two outputs in $P_i$ have energy difference at most $3J$ and each ordered pair occurs at most three times. Before propagation, the projected witness and Cauchy–Schwarz therefore imply
$$
 \sum_{\substack{\alpha,r,u\\{\rm physical\ transitions}\\ |Y_r-Y_u|\le3J}}
 w_u |(Q_\alpha)_{ru}|^2 \ge c\beta^{-6}e^{-2NJ}.
$$
Adding the transfer multiplier $(\lambda_r/\lambda_u)^t\ge e^{-3tJ}$ gives $V c_2(t)$ as the bound's physical comparison. The powers of the original two-step mark are $(t-2)/2,(N-t-2)/2$; inserting $T_{\chi_\alpha}=TQ_\alpha T$ yields exactly $t/2,(N-t)/2$. The complete four-spinor adjoint interchanges the two thermal arcs. [Spectral identity, (2) and (4)–(5)](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md)

For the two original spin readouts the symmetric shell is closed under exchanging $r,u$. In the physical spectral cone $b_j\ge|a_j|$, its equal-time squared mass divided by $V$ is $\sum_{j\ {\rm shell\ transitions}} b_j\cosh(NE_j/2)$, where $E_j=|Y_r-Y_u|$. Both readouts on the complement are nonnegative separately. On the shell, $e^{-|N/2-t|E_j}/\cosh(NE_j/2)\ge e^{-3\max(t,N-t)J}$. Thus
$$
 c_2(t)-|c_1(t)|
 \ge \frac{c}{V\beta^6}\exp[-(2N+3\max(t,N-t))J].
$$
The mixed Ward determinant requires an additional relative sign estimate. [Original spectral cone and spin readouts, (8)–(9)](../../b08_complete_current_energy_20261128/integrated/sources/full_physical_chi_faithfulness.md)

**Electric/magnetic Gram matrix.** For a unit complex pair $(a,b)$ in these same vertex units, the directed Gram form is the spin-summed squared norm of $T^{t/2}(aQ^E_\alpha+bQ^B_\alpha)T^{(N-t)/2}$ divided by $V Z_N$. Set $J=\lceil240\log N\rceil$. When $|a|\ge N^{-10}$ use $(a/|a|)A_\alpha$ in the scalar pairing. It has the original norm and makes the real witness at least $c|a|\beta^{-3}$, since $[Q^B_\alpha,f]=0$. The mixed vertex satisfies the original graph bound uniformly. The truncation error is $O(N^{-21})$, so projected Cauchy–Schwarz gives the same directed floor with an extra $N^{-20}$.

For $|a|<N^{-10}$ the full-cap magnetic one-sided window already contains squared equal-time weight at least $cV/\beta$ in $\lambda_s/\lambda_r\le N^{10}$. Its reverse tail $Y_s-Y_r>J$ costs at most $C V e^{-NJ}$ by the magnetic operator norm. For a fixed eigenstate $s$, test (6) with the bra in $|Y_r-Y_s|\le J$. Duality bounds the compressed electric vector by $CV(1+Y_s+J)^2$. Its thermal root-mean-square cost times $|a|$ is at most $C N^{-10} V(1+V+J)^2=O(N^{-1})$, whereas the retained magnetic norm times $|b|$ is at least $c\sqrt{V/\beta}$. The triangle inequality leaves positive mass on this symmetric window. Combining both cases, the least directed Gram eigenvalue is at least $c N^{-20}(V\beta^6)^{-1}\exp[-(2N+3t)J]$ at sufficiently large cutoff. The complex combination uses no time reflection. [Magnetic one-sided window](magnetic_spectral_window.md) · [Magnetic norm](ordered_magnetic_norm.md)

**Checks.** The published exact incidence, CAR, shell-quadratic and two-step time replays were run. I separately tested the two directed shell bounds on eight states with transfer eigenvalues $2^{-i}$, $0\le i<8$, shell width $2\log2$, $N=36$, $t=12$, plaquette-test entries $f_{ru}=((r+u)\bmod3-1)/8$ and current entries $Q_{ru}=2r-u+1+\mathrm i(r-2u+1)$. Exact arithmetic verified the commutator pairing with $A=[Q,f]$, every principal minor in the shell density comparison, the threefold-overlap bound and the $(12,24)$ thermal powers. Both omitted-tail directions had populated transitions. The infinite-dimensional estimates above use the Wilson convolution, its positive eigenvalues and the physical first-order form.

## Centered differences, observed histories and the signed spectral remainder

Reviewed and signed by OpenAI Codex, scientific scope reviewer, 29 November 2026.

For $u\in[\epsilon N,(1-\epsilon)N]$ with $0<\epsilon<1/3$, the exponents $2N/u$ and $2N/(N-u)$ have reciprocal sum $1/2$. The integer thermal moment of order $\lceil4/\epsilon\rceil$ controls both required moments by monotonicity of probability $L^p$ norms. Schatten Hölder with (6) then bounds the squared propagated norm of each of the complete and electric columns, divided by $VZ_N$, by $C_\epsilon V(1+V)^8$. This holds for the four spin rows together. The convexity interpolation in the centered-time estimate costs at most $2\cdot600/(1/3-\epsilon)$ in units of $\log N$. Taking $\epsilon\downarrow0$ gives $3600$. [Centered-time estimate](../electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current)

For either original $\tau_i$, $i\in\{1,2\}$, write $\left.\tau_i\right|_{E_j>L\log N}$ for the discarded terms of (24) with physical transfer gap $E_j=\log(\lambda_r/\lambda_s)>L\log N$, $\lambda_r>\lambda_s$. The upper costs of $-\log c_2(t)/(N\log N)$ in the [sharper current window](../sharper_current_window.md) are $42$ on the full mass cap and $18$ on the October forest interval. At $t=N/3$, for every fixed $L>0$, taking the mass supremum on the indicated domain,
$$
 \limsup_{N\to\infty}\frac{1}{N\log N}
 \log\sup_m
 \frac{\big|\left.\tau_i\right|_{E_j>L\log N}\big|}{c_2(t)}
 \le \begin{cases}42-L/3 & \text{on the full mass cap},\\18-L/3 & \text{on the forest interval}.\end{cases}
$$
Indeed $T_{\chi}=TQ_\chi T$ and $T_{\chi^E}=TQ^E T$ replace the power $(\lambda_r\lambda_s)^{(N-4)/2}$ in (24) by $(\lambda_r\lambda_s)^{N/2}$ on the middle matrix elements. Both absolute hyperbolic factors, including the centered derivative, obey
$$
 2(\lambda_r\lambda_s)^{N/2}\sinh E_j\cosh[(N/2-t)E_j]
 \le 2\lambda_r^{(1-\epsilon)N}\lambda_s^{\epsilon N}
        e^{-(t-\epsilon N-1)E_j}.
$$
The original spin matrices are the identity and $\gamma_0$, both of norm one. Apply Cauchy–Schwarz to the two actual columns at $u=(1-\epsilon)N$ with the displayed positive weight. After division by $VZ_N$, the absolute tail of either readout is bounded by $2C_\epsilon V(1+V)^8 e^{-[(1/3-\epsilon)N-1]L\log N}$. Dividing by the sharper complete-current floor and then taking $\epsilon\downarrow0$ proves the claim. Taking $L=129$ on the full mass cap or $L=57$ in the forest gives rate $-1$. A sign certificate still needs a signed lower margin on the retained sum. The identity $2\tau_1=-\partial_0^c G_{BB}+\partial_0^c G_{EE}+\partial_0^c c_2$ gives the sufficient comparison $-\partial_0^cG_{BB}\le-\partial_0^cG_{EE}$ for $\tau_1<0$. The second readout has the independent $\gamma_0$ overlap. [Original signed sums, (24)–(27a)](../../b08_running_mass_20261128/inputs/electric_magnetic_derivative_gram.md)

For the observed-history estimate, fix a mass on the forest interval at $K_0=1$ and one filtration of recorded observations. With $s_N=N\log N$, the area tail costs $206(4-1/2)=721$. The first-crossing bounds on the source tail, area indicator and total source have respective logarithmic rates $-2/3,-1/3,-1/6$ on speed $s_N$. The separate sign exception has probability at most $C e^{-c\beta^2}$. Off their union the two conditional signed denominators are at least $3/4$ and $1/2$. The quotient difference has rate at most $\max(-720-1/3,-720-2/3+1/6)=-720-1/3$. Division by the unconditional least Gram eigenvalue costs $720$, simultaneously over prefixes of this filtration. The bounds are uniform in the fixed mass under its corresponding absolute vacuum law. The observation likelihood and source share the same flat lift in each conditional integral. The Lean source and both compiled object hashes agree with the receipt. Its theorem establishes the one-step integrated norm inequality. The forest estimate, first-crossing argument and conditional signed division are supplied in the manuscript. [Observed histories](../sparse_center_current.md#error-on-arbitrary-observed-histories) · [Lean theorem](../OctoberObservedCurrent.lean) · [Build receipt](../observed_current_receipt.json)

The same estimate controls the two original Ward products. With $Z_N$ the original partition and $P$ its unnormalized tuning numerator, the original current identities give
$$
 \delta=c_1\tau_2-c_2\tau_1,\qquad
 P/Z_N^2=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2 .
$$
The $-2\tau_i$ contributions to $s_i$ cancel in $s_2\tau_1-s_1\tau_2$. The spectral cone $b_j\ge |a_j|$ yields $|c_1|\le c_2$. It also bounds $|\partial_0^c c_i|/c_2$ by the square root of the relative centered-current norm squared in (14), by scalar Cauchy–Schwarz with weights $b_j\cosh[(N/2-t)E_j]/c_2$. Thus this ratio costs only a power of $N$. Cutting only the two $\tau_i$ sums in either product gives error in units of $c_2^2$ with upper rate $42-L/3$ on the full cap and $18-L/3$ in the forest. [Source identities, (2)–(3)](../../b08_actual_signal_20261128/source_norm/sources/physical_current_discrete_wronskian.md) · [Mass and determinant, (2.2) and (3.2)](../../b08_running_mass_20261128/inputs/condition_updated.md)

One can also cut every factor in both products at the same $E_j\le L\log N$. For $x=c_i,\partial_0^c c_i$, the omitted absolute sum in units of $c_2$ has the same respective upper rates by the preceding endpoint inequality with two complete columns. For the undifferentiated $c_i$ the elementary bound uses $\cosh[(N/2-t)E_j]$ alone. Let a subscript $\le$ denote retention of this spectral range in each factor. Cauchy–Schwarz in the positive weight $2(\lambda_r\lambda_s)^{N/2}\cosh[(N/2-t)E_j]/(VZ_N)$ bounds $|\tau_{i,\le}|^2$ by the unnormalized centered-current norm squared times $G_{EE}(t)$, using the original coherent adjoints of both sources. From (14) the first factor is at most $c_2N^{253}$ on the full cap and $c_2N^{109}$ in the forest for all sufficiently large $N$ by the sharper centered estimate, and the endpoint Schatten argument bounds $G_{EE}(t)$ by a power of $N$. Consequently
$$
 \limsup_{N\to\infty}\frac{1}{N\log N}
 \log\sup_m\frac{|\tau_{i,\le}|}{c_2}\le \begin{cases}21 & \text{on the full mass cap},\\9 & \text{on the forest interval}.\end{cases}
$$
For each product $x\tau_i-x_{\le}\tau_{i,\le}=x(\tau_i-\tau_{i,\le})+(x-x_\le)\tau_{i,\le}$. Its error divided by $c_2^2$ has rate at most $63-L/3$ on the full cap and $27-L/3$ in the forest. Taking $L=192$ on the full mass cap or $L=84$ on the forest interval gives rate $-1$ for both the fully restricted $\delta$ and the fully restricted $P/Z_N^2$, at the original period, coupling and separation. A nonzero determinant margin or a numerator sign change still requires estimates within this spectral range. [Spectral cone](../../b08_complete_current_energy_20261128/integrated/sources/full_physical_chi_faithfulness.md) · [Centered norm, (14)](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md)
