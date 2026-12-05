# The original compensated integral on a smaller set of physical block rows

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Use the original running family $N=32\cdot3^j$, $V=N^4$, with the coupling in the [energy law](running_energy_law.md). The physical comparison mass is $m=1/N$. The same-field weight $G_3=p_m^3p_{\sqrt3 m}/p_{\sqrt2m}^3$ dominates every original fixed-resolution terminal word up to the constant of the [sharp compensated comparison](compensated_mass_sharp_constants.md). Here $p_s=\operatorname{Pf}(C D_s)$ with $D_s=D+s(1-D)$. The ordinary zero-mass normalization is $Z_0=\int p_0\,d\mu_\beta$, with the entire original gauge weight in $d\mu_\beta$.

Use an intermediate power of three $b$ dividing $N/32$ with $\beta^{1/8}=o(b)$ and $b=o(N^{1/6})$; the greatest power of three at most $\beta^{1/4}$ is one choice for sufficiently large $N$. Stack the original rows $\sqrt{t_b}Q_b$ and the smaller physical averages from the [adaptive lift](adaptive_physical_block_lift.md) into the same real row map $F$. Its row count is $r_b+\operatorname{rank} J$, where $r_b=12V/b^4$. Let
$$
 A_s=D_s+F^*F,\qquad
 P_s=\operatorname{Pf}(C A_s),\qquad
 U_s=|\det(1-FA_s^{-1}F^*)|^{1/2}.
$$
These quantities are evaluated at the same gauge field for all signed masses. In particular $A_0$ is local in the sense of the exponential inverse bound in the adaptive proof; its norm-inverse bound is $28b^2$. The subset of rows selected from the field does not depend on $s$.

For every fixed $\epsilon>0$, restrict the integrals below to the fields $\mathcal E_\epsilon$ with
$$
 r_b+\operatorname{rank}J\le \epsilon V/\sqrt\beta .
$$
The original unconditioned compensated ratio differs, up to a multiplicative factor tending to one and an additive exponentially small error, from
$$
 \frac1{Z_0}\int_{\mathcal E_\epsilon} d\mu_\beta\,P_0
 \prod_{\delta\in\{-1,1\}\ {\rm mass\ signs}}
 \frac{U_{\delta m}^{3/2}U_{\delta\sqrt3m}^{1/2}}{U_{\delta\sqrt2m}^{3/2}} .
 \tag{1}
$$
An exact representation of its original denominator is $Z_0=\int P_0 U_0\,d\mu_\beta$ over the whole field space. The subscript in $U_0$ here denotes the zero-mass residual determinant just defined. It can vanish. No fieldwise ratio at this mass is taken. The spin and colour source spaces, gauge histories and signs in (1) are those of the original construction.

## All modes removed by the positive lifted scalar

For $|s|28b^2<1$, invert $A_s=A_0[1+s A_0^{-1}(1-D)]$ by its norm-convergent series. The Pfaffian $P_s$ is strictly positive for such real $s$ by continuity from $P_0>0$ and Majorana reality. The determinant lemma gives $|p_s|=P_s U_s$, including at zero. The [fine mass formula](spectral_mass.md) gives $|p_{-s}|=p_s>0$ for positive $s$ in the indicated range. Thus the signed geometric product giving $G_3$ is exact and all residual denominators in (1) are positive.

Write $M=28b^2$. In the signed product of the three lifted Pfaffians, the logarithm after dividing by $P_0$ has the convergent expansion
$$
 -\frac14\sum_{n\ge3\ {\rm log\ determinant\ series}}
 \frac{(3-3\cdot2^n+3^n)m^{2n}}{n}
 \operatorname{Tr}[(A_0^{-1}(1-D))^{2n}].
$$
The geometric mean at opposite masses cancels the odd powers, and the displayed coefficient vanishes at $n=1,2$. This is the [first-block cancellation](first_block_compensated_vacuum.md) with the adaptive all-field bound replacing 156. Since the trace has $12V$ coordinates and $0\le3-3\cdot2^n+3^n\le3^n$ for $n\ge3$, the absolute logarithm is at most
$$
 \eta_N=\frac{27V(Mm)^6}{1-3(Mm)^2}
 =\frac{27\cdot28^6 b^{12}}{N^2[1-3(28b^2/N)^2]}\longrightarrow0 .
 \tag{2}
$$
The estimate is fieldwise and remains valid for singular massless outputs.

## Rank of the residual determinant in original vacuum units

For parent side $a$ the number of failed cells is bounded both by $V/a^4$ and by $C a^4 E$, where $E$ is the Wilson energy. This follows by the face-witness proof in the adaptive lift. Summing their minimum over the geometric scales costs at most $C\sqrt{VE}$ by splitting at $(V/E)^{1/8}$; for $E=0$ there are no failed cells. More precisely the second bound uses only faces with
$$
 E_f=1-\operatorname{Tr}(U_f)/2>2^{-27}a^{-4},
$$
because the squared adjoint chord is at most $8E_f$. The number of extra rows is at most $12\cdot81$ times the sum of these failed counts.

Fix a large $H>0$. The geometric count of all parent cells with $a>H\beta^{1/8}$ contributes at most $C V/(H^4\sqrt\beta)$ rows. Smaller failed parents can charge only faces satisfying $\beta E_f>2^{-27}\sqrt\beta/H^4$. Summing their $a^4$ bounds gives at most
$$
 C H^4\sqrt\beta\!
 \sum_{\substack{f\ {\rm plaquettes}\\
          \beta E_f>2^{-27}\sqrt\beta/H^4}} E_f
$$
rows. Constants here and below are independent of $H,N$. Choose $H$ sufficiently large for the first count to be at most $\epsilon V/(3\sqrt\beta)$. The original $r_b$ is also below this quantity for large $N$. It suffices for the remaining sum of Wilson deficits to be at most $\delta V/\beta$ with $\delta=\epsilon/(3CH^4)$.

Under each normalized physical vacuum at mass $0$ or $1/N$, the failure probability of that last bound is at most $e^{-c_\delta V}$ for all sufficiently large $N$. Indeed the total $\beta E/V$ has its unique large-deviation minimum at $9/2$. For a fixed $B$, the sum over all six oriented face planes per site of the truncated readings $\min(\beta E_f,B)$, divided by $V$, concentrates exponentially about six times the truncated mean of $\chi_3^2/4$ by the [local Wilson law](running_local_wilson_law.md). The function is bounded Lipschitz on the rescaled fundamental plaquette matrix since $\beta E_f=\|\sqrt\beta(U_f-1)\|^2/2$. As $B$ increases this limiting sum tends to $9/2$. Choose $B$ so that its deficit is below $\delta/8$. When the moving threshold exceeds $2B$, each reading above it is bounded by twice the difference between its value and its $B$-truncation. Concentration of the two averages, each within $\delta/8$ of its limit, now proves the exponential estimate.

The [relative pressure bound](massless_relative_pressure.md) gives $\log(Z_{1/N}/Z_0)=o(V)$. Since $0\le G_3\le p_{1/N}$ by the sharp comparison, there is $c_\epsilon>0$ such that
$$
 \frac1{Z_0}\int_{\mathcal E_\epsilon^c}(p_0+G_3)\,d\mu_\beta
 \le e^{-c_\epsilon V}
$$
for all sufficiently large $N$. Writing the integral (1) as $I_\epsilon$, the precise conclusion is
$$
 e^{-\eta_N} I_\epsilon\le
 \frac{\int G_3\,d\mu_\beta}{Z_0}
 \le e^{\eta_N} I_\epsilon+e^{-c_\epsilon V}.
$$
This proves the stated reduction on the actual running gauge domain. Estimating the nonlinear residual integral itself uniformly in $N$ remains open.
