# Propagation of the complete Wilson–Majorana current from its local commutator

For the original signed cap $|m|\le1/2592$, fixed $K_0>0$, $\beta=4\log N/K_0$, $V=N^3$, and sufficiently large $3\mid N$, set $J=\lceil200\log N\rceil$. At every physical separated time of the complete two-step mark,
$$
 \boxed{c_2(t)\ge\frac{c}{V\beta^6}
 \exp\bigl(-[2N+3\min(t,N-t)]J\bigr).}                                  \tag{1}
$$
In particular $c_2(N/3)\ge c(V\beta^6)^{-1}e^{-3NJ}$ uniformly in the mass. All transfer powers, the complete electric and magnetic terms, their interference, and the original $Z_N$ enter (1).

## A scalar pairing with the original differential vertex

In the potential-centered representation let $Q_\alpha$ be the original complete normalized first-order vertex, so $T_{\chi_\alpha}=TQ_\alpha T$, $\alpha$ running over the four spinor outputs. Take $f=\operatorname{tr}_2 U_p/2$ at one fixed spatial plaquette. Write $A_\alpha$ for the bounded comparison of $[Q_\alpha,f]$ in [the local electric commutator proof](electric_commutator_window.md): in its conjugate by $M_g^{-1}$ on the left and $M_g$ on the right, keep the exact upper rows and use $1/17$ times the original unconjugated lower annihilation rows, including the factor $2/\beta$. Here $M_g=(vF_m^{\rm can})^{1/2}$. Let $\rho=T^N/Z_N$ on the physical space. In the direct sum of the four thermal column spaces, the local proved estimates are
$$
 \sum_\alpha\|[Q_\alpha,f]\rho^{1/2}\|_2^2=D_0\ge c_0\beta^{-3},
 \qquad
 \sum_\alpha\|([Q_\alpha,f]-A_\alpha)\rho^{1/2}\|_2^2\le q^2D_0,
 \quad q=\sqrt{1-2591/(2592\cdot17)}<1 .
$$
Cauchy–Schwarz gives the real scalar lower bound
$$
 \operatorname{Re}\sum_\alpha\operatorname{Tr}_{\rm phys}
      (\rho A_\alpha^\dagger[Q_\alpha,f])\ge(1-q)c_0\beta^{-3}.           \tag{2}
$$
Each $g=f,A_\alpha,fA_\alpha$ has bounded operator norm $\|g\|\le C$ uniformly: the two CAR coefficient rows of the localized comparison have bounded Euclidean norms and the Gaussian half conjugation on this space costs at most $\sqrt{128}$. For these three choices $M_g^{-1}g M_g$ is a sum of a bounded number of CAR or scalar words of fundamental degree at most eight, supported on the fixed plaquette. All three operators preserve the physical space.

## A bilinear bound for the full current on transfer-energy intervals

Let $U$ be the polar unitary of $K^{1/2}M_g=UT^{1/2}$, and $T_{\rm kin}=UTU^\dagger=K^{1/2}vF_m^{\rm can}K^{1/2}$. Use $C_T=e^{40V}\lambda_0^{3V}$, where $\lambda_0$ is the largest one-link Wilson eigenvalue, and let $Y=\log(C_T/T)$ or $\log(C_T/T_{\rm kin})$ in the corresponding presentation. The same notation for these unitarily equivalent nonnegative energy operators will be used only in their own presentations. Each has discrete spectrum with finite multiplicities.

Work first on a finite span of eigenvectors of the full kinematic $T_{\rm kin}$, including charged intermediate states. For an electric Haar derivative $D=D_i^j(x)$, the full normalized density derivative satisfies
$$
 \left\|T_{\rm kin}^{-1/2}[D,T_{\rm kin}]T_{\rm kin}^{-1/2}\right\|
 \le C(1+\beta).                                                          \tag{3}
$$
Indeed $D$ commutes with $K$, $|Dv|\le4\beta v$, and the [relative complete fermionic density derivative](../../b08_complete_current_energy_20261128/integrated/sources/weighted_wilson_source_transport.md) is bounded by a constant for an outgoing plus incoming derivative on this mass cap. Thus $-C(1+\beta)vF\le D(vF)\le C(1+\beta)vF$ as matrix multipliers. Kinetic congruence gives (3) as a bounded form, including its closure. This step takes no inverse of a kernel differentiated at fixed field.

Let $P_j$ project onto $j\le Y<j+1$ for an integer $j\ge0$. In the kinetic presentation let $H=\sum_e\log(\lambda_0/\lambda_{n_e})$, where $n_e$ is the whole nonnegative highest-weight index on the spatial link $e$ and $\lambda_n=2e^{-\beta}I_{n+1}(\beta)/\beta$. The established positive-form inequality is
$$
 e^H=\lambda_0^{3V}K^{-1}\le C_T T_{\rm kin}^{-1}.                       \tag{4}
$$
On any unit vector of $P_j$, the probability for $H>z$ is at most $\min(1,e^{j+1-z})$. The [Wilson recurrence](magnetic_spectral_window.md) gives $n_e\le\lceil\beta\rceil+H/\log2$. The link Casimir is $n_e(n_e+2)/4$. Integrating the squared tail bounds each of the two first derivatives in $D$ and yields $\|DP_j\|\le C(1+\beta+j)$.

For $u$ in this entire unit energy interval put $w=T_{\rm kin}^{-1/2}u$ and $X=\|T_{\rm kin}^{1/2}Dw\|$. The exact identity
$$
 X^2=\langle Dw,D T_{\rm kin}w\rangle-\langle Dw,[D,T_{\rm kin}]w\rangle
$$
is valid since the finite transfer spectral sums are smooth. Both $w$ and $T_{\rm kin}w$ are in $P_j$. The first term has absolute value at most $C(1+\beta+j)^2\|w\|\|T_{\rm kin}w\|\le\sqrt e C(1+\beta+j)^2\|u\|^2$. Equation (3) bounds the second term by $C(1+\beta)X\|u\|$, with the full kinematic transfer on $Dw$. The scalar quadratic inequality gives $X\le C(1+\beta+j)\|u\|$. Summing unit intervals with Cauchy–Schwarz and $\sum_{j\ge0}(1+j)^{-2}<\infty$ now gives
$$
 \|T_{\rm kin}^{1/2}D T_{\rm kin}^{-1/2}u\|
 \le C(1+\beta)\|(1+Y)^2u\|                                               \tag{5}
$$
on finite spectral sums. Only the resulting form extension is used on general test columns.

For one ordered electric coherent row define its bounded insertion $G=T_{\rm kin}^{-1/2}K^{1/2}vF[\lambda]K^{1/2}T_{\rm kin}^{-1/2}$. Its norm is bounded by a uniform constant by [the complete half-source factorization](../../b08_ordered_current_20261129/thermal/full_transfer_source_frame.md) for both coherent orders. The corresponding contribution to $U Q_\alpha U^\dagger$ is $T_{\rm kin}^{-1/2}\{D,T_{\rm kin}^{1/2}G T_{\rm kin}^{1/2}\}T_{\rm kin}^{-1/2}/\beta$, with its original spin matrix. In a matrix element move the left derivative onto its bra using Haar skew-adjointness. Its two terms then cost, respectively, $\|T_{\rm kin}^{1/2}DT_{\rm kin}^{-1/2}u\|\,\|G\|\,\|w\|/\beta$ and the same expression with bra and ket exchanged. This places no derivative on $G$. There are $9V$ electric occurrences and a fixed number of spin positions. The magnetic term has norm at most $C\sqrt V$ by the [full ordered identity](ordered_magnetic_norm.md). Unitary transport of (5) back to the original potential-centered presentation consequently gives
$$
 |\langle u,Q_\alpha w\rangle|
 \le CV\big(\|(1+Y)^2u\|\,\|w\|
           +\|u\|\,\|(1+Y)^2w\|\big).                                   \tag{6}
$$
The complete original electric expression was retained. Formula (6) applies first to finite spectral sums and uniquely extends their bilinear form to the two indicated energy domains.

## Thermal control of both tails of the three tests

Let $s$ be a physical transfer eigenstate with eigenvalue $\lambda_s>0$, $Y_s=\log(C_T/\lambda_s)$ and $w_s=\lambda_s^N/Z_N$. On $U|s\rangle$, (4) gives $\langle e^H\rangle\le e^{Y_s}$. This implies $\langle(1+H)^8\rangle\le C(1+Y_s)^8$ by the same tail integral used above. The finite-word inverse-domain estimate in [the spectral-window proof](magnetic_spectral_window.md), applied to $M_g^{-1}gM_g$, therefore gives individually
$$
 \sum_r |g_{rs}|^2 e^{Y_r-Y_s}
 =\|T^{-1/2}gT^{1/2}|s\rangle\|^2
 \le C(1+Y_s)^8,\qquad g=f,A_\alpha,fA_\alpha.                           \tag{7}
$$
A word of degree eight on the same plaquette can repeat its links; the fixed-offset proof there counts total multiplicity. There are only a fixed number of terms, so no volume factor occurs in (7). The scalar $1/\beta$ of the two marked tests can be discarded for this upper bound. The true inverse domain follows by Fourier approximation and closedness of $K^{-1/2}$. In particular, for each $s$ all three $g|s\rangle$ belong to $\operatorname{Dom}T^{-1/2}$. Approximating each by finite transfer projections gives convergence in that graph norm. Since $T^{1/2}=M_g K^{1/2}U$ maps square-integrable vectors to smooth functions at fixed cutoff, this convergence is also convergence in every fixed spatial Sobolev norm. Thus on the three smooth test vectors the form in (6) equals the original differential expression. This identification does not require arbitrary smooth vectors to belong to an inverse-transfer domain.

The [vacuum partition bound](ordered_magnetic_norm.md) gives $\sum_s w_s e^{Y_s}=C_T Z_{N-1}/Z_N\le e^{C V}$ on the running family. Therefore $\sum_s w_s(1+Y_s)^k\le C_k(1+V)^k$ for all fixed $k$. For an energy column $a_s$, measure its squared thermal graph norm by $\sum_s w_s\|(1+Y)^2a_s\|^2$. For each of the three $g$, its entire column $a_s=g|s\rangle$ has squared thermal graph norm at most $C(1+V)^{12}$. On $Y_r\le Y_s$ this uses $\|g\|\le C$. On $Y_r>Y_s$, use $(1+Y_r)^4\le C(1+Y_s)^4e^{(Y_r-Y_s)/2}$ and (7).

Partition the spectrum into $\Pi_b=1_{[bJ,(b+1)J)}(Y)$, $b\ge0$, with $J$ in (1). If $s\in\Pi_b$, retain only outputs in $P_b=\Pi_{b-1}+\Pi_b+\Pi_{b+1}$, with $\Pi_{-1}=0$. The omitted outputs have $|Y_r-Y_s|\ge J$. Their squared thermal graph norm is at most
$$
 C(1+V)^{12}e^{-J/2}.                                                      \tag{8}
$$
For $Y_r\ge Y_s+J$ the preceding bound uses an extra $e^{-J/2}$ by spending the entire moment (7). For $Y_s\ge Y_r+J$, exchange the summation order and use $w_s=w_r e^{-N(Y_s-Y_r)}\le e^{-NJ}w_r$. Then $\sum_s|g_{rs}|^2\le\|g^\dagger\|^2$ and the graph weight is $(1+Y_r)^4$ at the output. These two arguments apply to non-self-adjoint tests as well.

## Comparison with the original separated current

Expanding (2) in the physical eigenbasis gives the real part of
$$
 \sum_{\alpha,s} w_s\big[
 \langle A_\alpha s,Q_\alpha f s\rangle
 -\langle fA_\alpha s,Q_\alpha s\rangle\big],                              \tag{9}
$$
where $g s$ means $g|s\rangle$ and $f=f^\dagger$. In each input interval $\Pi_b$ project the three test outputs $A_\alpha s, f s,fA_\alpha s$ by $P_b$. The input $s$ itself is already retained. By (6), Cauchy–Schwarz in $w_s$, and (8), the total absolute error of projecting (9) is at most $C(1+V)^{13}e^{-J/4}$. Indeed each full thermal graph norm costs at most $C(1+V)^6$ and an omitted graph norm gains $e^{-J/4}$. Projections commute with $Y$. Since $V=N^3$ and $J\ge200\log N$, this is at most $C' N^{-11}$, smaller than half of (2) for all sufficiently large cutoffs. The real part of the projected expression is therefore at least $c_1\beta^{-3}$.

Inside these intervals, positivity and the spectral weights of $\rho$ give the operator inequality
$$
 P_b f\Pi_b\rho\Pi_b f^\dagger P_b\le e^{2NJ}\|f\|^2 P_b\rho P_b.         \tag{10}
$$
Indeed the ratio of the largest thermal weight on $\Pi_b$ to the smallest one on $P_b$ is at most $e^{2NJ}$. Each $P_b$ is finite rank. Apply Cauchy–Schwarz to the sum over $s,b,\alpha$ of the projected first term of (9). The first squared sum is at most $\sum_\alpha\|A_\alpha\|^2$. The other squared sum equals
$$
 \sum_{b,\alpha}\|P_b Q_\alpha P_b f\Pi_b\rho^{1/2}\|_2^2
 \le e^{2NJ}\|f\|^2
      \sum_{b,\alpha}\|P_b Q_\alpha P_b\rho^{1/2}\|_2^2.
$$
For each retained transition $(r,u)$ within $P_b$, $|Y_r-Y_u|\le3J$, and it belongs to at most three overlapping bins. The full exact positive spectral formula hence gives
$$
 \sum_{b,\alpha}\|P_b Q_\alpha P_b\rho^{1/2}\|_2^2
 \le 3e^{3tJ}\sum_{\alpha,r,u}
   w_u |(Q_\alpha)_{ru}|^2 (\lambda_r/\lambda_u)^t
 =3e^{3tJ} V c_2(t).                                                       \tag{11}
$$
Here $Q_{\alpha,ru}$ are original matrix elements of the complete differential current; the last equality uses $T_{\chi_\alpha}=TQ_\alpha T$, so the two boundary factors are included in the displayed time exponent. The projected second term of (9) has Cauchy factors bounded by $(\sum_\alpha\|fA_\alpha\|^2)^{1/2}$ and $(\sum_{b,\alpha}\|P_b Q_\alpha\Pi_b\rho^{1/2}\|_2^2)^{1/2}$. The latter is bounded by the square root of the left side of (11). Thus
$$
 c_1\beta^{-3}\le C e^{NJ+3tJ/2}\sqrt{V c_2(t)}.
$$
Squaring and using the original complete four-spinor adjoint symmetry $c_2(t)=c_2(N-t)$ proves (1). The argument bounds the full signed selfcorrelation on the complete mass cap. It leaves the independent mixed Ward numerator and the tuning conditions open.

[Exact finite checks](check_complete_commutator_propagation.py) verify the derivative quadratic identity, the exponent of the two-step mark, both commutator placements, the positive interval-order comparison, the overlap bound, and the numerical powers. The arbitrary-volume estimates are the analytic inequalities above.
