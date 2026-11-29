# Uniform rates for the two-source thermal Gram matrix

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Keep $V=N^3$, $3\mid N$, $\beta=4\log N/K_0$ for fixed $K_0>0$ and the original four-output Gram matrix $G(t)$ of the [electric and magnetic current](electric_magnetic_gram.md). Uniformly at every separated physical time, the negative logarithms divided by $N\log N$ have the following upper limits. The mass supremum is taken at each cutoff.

| Original mass domain | Complete $c_2(t)$ | Least eigenvalue of $G(t)$ |
|---|---:|---:|
| $|m|\le1/2592$ | $42$ | $57$ |
| October forest $\max(-1/2592,-3g_N^2/25)\le m\le1/2592$ | $18$ | $33$ |

Here $g_N^2=4/\beta$. Both estimates concern the original positive thermal quadratic form, including its electric–magnetic interference.

## Localized test tails

Use $f,A_\alpha, fA_\alpha$ from the [complete commutator proof](reviews/complete_commutator_propagation.md). For any of these bounded tests $g$, let $g_{rs}$ be its matrix elements on physical transfer eigenvectors. Set $Y_s=\log(C_T/\lambda_s)$ and $w_s=\lambda_s^N/Z_N$ as there. Each individual column satisfies
$$
 \sum_r |g_{rs}|^2\le C,\qquad
 \sum_r |g_{rs}|^2e^{Y_r-Y_s}\le C(1+Y_s)^8 .
$$
The full thermal root-mean-square graph norm, with squared weights $(1+Y_r)^4$ on outputs, is at most $C(1+V)^2$. Indeed the column mass on $Y_r-Y_s>u$ is at most $C\min(1,(1+Y_s)^8e^{-u})$. Integration of its fourth moment, splitting at $8\log(1+Y_s)$, gives at most $C[1+\log(1+Y_s)]^4$ for the positive part of this difference. Adding $(1+Y_s)^4$ and averaging proves the claim by the thermal moment bound. The full ordinary thermal norm is bounded.

Take an integer $J$ between two fixed positive multiples of $\log N$. On the upper tail $Y_r-Y_s\ge J$, the decreasing function $(1+Y_s+u)^4e^{-u}$ at $u\ge J\ge4$ bounds the weighted column by $C(1+Y_s+J)^4e^{-J}(1+Y_s)^8$. The lower tail $Y_s-Y_r\ge J$ costs $e^{-NJ}$ after interchanging $s,r$ and using the bounded row norm. Thus on the full cap the omitted graph and ordinary thermal norms are at most $C(1+V)^6 e^{-J/2}$ and $C(1+V)^4 e^{-J/2}$ respectively.

In the forest interval the thermal average of the first inverse moment improves to
$$
 \sum_{s,r} w_s |g_{rs}|^2e^{Y_r-Y_s}\le C.                              \tag{1}
$$
Indeed each conjugated test consists of a bounded number of words of degree at most eight on a fixed plaquette. On each representation offset, its squared half-kinetic multiplier is bounded by $C(1+\sum_{e\ {\rm leaf}}(n_e+8)/\beta)^8$, where $n_e$ is twice the link spin. Repeated link factors change $n_e$ by at most their total multiplicity. The [forest Casimir bound (3)](reviews/forest_magnetic_propagation.md) with $k=4$ bounds the thermal mean of this polynomial. The offset decomposition and domain passage of the complete theorem prove (1).

For $Y_s\le M V$ with fixed $M$ use (1) in the preceding upper graph estimate after taking $(1+M V+J)^4$ outside the sum. On $Y_s>M V$ use the individual inverse moment and $\sum_s w_s e^{Y_s}\le e^{C_0 V}$. For $M>2C_0+2$ the thermal integral of any fixed polynomial of $Y_s+J$ over this upper tail is $O(e^{-V/2})$. This retains the common $e^{-J}$ factor from the output cutoff. The omitted forest graph and ordinary thermal norms are therefore bounded by $C(1+V)^2e^{-J/2}$ and $Ce^{-J/2}$ respectively.

## Both thermal arcs in the same interval

Take unit input intervals $\Pi_b$ for $b\le Y<b+1$ and retain output states $P_b$ with $b-J\le Y<b+J+1$. Truncate the two original witness terms $\langle A_\alpha s,Q_\alpha f s\rangle$ and $\langle fA_\alpha s,Q_\alpha s\rangle$ at these output projections for each $s\in\Pi_b$. Only pairs in the two tails just bounded are omitted. Equation (6) of the complete theorem bounds each pairing by $CV$ times one ordinary norm times the other graph norm, in either order. The projections have norm one in both norms. Thermal Cauchy–Schwarz bounds the total truncation errors by
$$
 C(1+V)^7e^{-J/2}\quad\text{on the full cap},\qquad
 C(1+V)^3e^{-J/2}\quad\text{in the forest}.                                \tag{2}
$$

In the retained first pairing the squared Cauchy–Schwarz factor containing $Q_\alpha$ is at most
$$
 \sum_b \frac{C_T^N e^{-bN}}{Z_N}\|f\|^2\|P_b Q_\alpha P_b\|_2^2 .
$$
This follows by $\Pi_b\rho\Pi_b\le C_T^N e^{-bN}\Pi_b/Z_N$ and $P_b f\Pi_b f^\dagger P_b\le\|f\|^2P_b$. In the second pairing use the same bound with $f$ replaced by the identity on the input. Their opposite Cauchy–Schwarz factors are bounded by the original uniform test norms. For every retained matrix entry with both indices in $P_b$, its physical weight at time $t$ obeys
$$
 \lambda_r^t\lambda_u^{N-t}/Z_N
 \ge C_T^Ne^{-(b+J+1)N}/Z_N .
$$
Each pair occurs for at most $2J+2$ integer $b$. If the modulus of the retained witness is at least $d$, the normalized propagated quadratic form of these same rows is consequently at least
$$
 \frac{c d^2}{V(2J+2)}e^{-N(J+1)}.                                         \tag{3}
$$
All comparisons are on finite-rank rectangles before summing their positive norms.

For the complete current, the electric commutator gives $d\ge c\beta^{-3}$ after truncation provided the error in (2) is $o(\beta^{-3})$. On the full cap use $J=\lceil(42+\epsilon)\log N\rceil$ for fixed $\epsilon>0$; in the forest use $18+\epsilon$ instead of $42+\epsilon$. Equation (3), followed by $\epsilon\downarrow0$ after the large-cutoff limit, proves the two complete-current rates.

For the normalized complex mixture $aQ^E+bQ^B$, first take $|a|\ge N^{-15/2}/\beta$. The phase-corrected witness has size at least $c N^{-15/2}\beta^{-4}$. The choices $J=\lceil(57+\epsilon)\log N\rceil$ on the full cap and $J=\lceil(33+\epsilon)\log N\rceil$ in the forest make (2) smaller than half this bound eventually. For $|a|<N^{-15/2}/\beta$ use the magnetic retained norm on $|Y_r-Y_s|\le J$, at least $c\sqrt{V/\beta}$. The [electric column bound](electric_magnetic_gram.md#small-electric-coefficient) gives its entire competing norm at most
$$
 C|a|V(1+V+J)^2\le C N^{3/2}/\beta=o(\sqrt{V/\beta}).
$$
Since $|b|>1/2$ eventually, restoring the positive thermal powers gives a quadratic form at least $c e^{-tJ}/\beta$. This proves the two least-eigenvalue rates for all complex coefficient pairs.

## Consequences at the prescribed coupling

On the October forest family at $K_0=1$, the [total-area comparison](sparse_center_current.md) costs $-(7/2)L$ in units of $N\log N$ when at most $LN$ faces differing from a maximizing periodic lift are retained. Thus **ten faces per unit of the side length**, i.e. at most $10N$ faces in the whole torus, suffice for every complex Ward-current Gram direction, with relative rate at most $33-35=-2$. For the complete current alone $6N$ faces suffice, at relative rate at most $18-21=-3$. The respective restricted signed vacua are eventually positive.

For the original complete-current centered time difference at $t=N/3$, replace the complete lower rate $600$ in the [Schatten and log-convexity argument](electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current) by $42$ or $18$. Its normalized squared centered-difference norm plus one has logarithmic upper rate at most $252$ on the full cap and $108$ on the forest interval, in units of $\log N$. The scalar Ward ratio still requires the signed centered electric readouts.

The same area comparison applies to the **two signed Ward polynomials** with their original time differences and independent histories. Write $P/Z_m^2$ and $\widehat\delta/Z_m^2$ for the physically normalized numerator and determinant; attach a subscript “ret” to the corresponding quantities computed with each history restricted to $|D|\le11N$ and with its own signed partition. Each one-history normalized row has absolute value at most a polynomial by the fixed-degree forest bound, also on the retained set after normalization. Telescoping either ordered product therefore preserves the upper error rate $-(7/2)11=-77/2$ in units of $N\log N$. At $t=N/3$ the complete-current floor supplies the estimate
$$
 \limsup_{N\to\infty}\frac1{N\log N}\log\sup_m
 \frac{|P/Z_m^2-(P/Z_m^2)_{\rm ret}|
       +|\widehat\delta/Z_m^2-(\widehat\delta/Z_m^2)_{\rm ret}|}
      {c_2(t)^2}
 \le 36-77/2=-5/2 .                                                        \tag{4}
$$
The supremum is on the same forest interval at $K_0=1$. One can use $c_{2,\rm ret}(t)^2$ in (4), since the complete-current comparison gives relative convergence to one.

For example, a sequence of retained masses in this interval with
$$
 |(\widehat\delta/Z_m^2)_{\rm ret}|\ge
 c_{2,\rm ret}(t)^2 e^{-N\log N},
 \qquad N(P/\widehat\delta)_{\rm ret}\longrightarrow0
$$
would give an admissible sequence for the unrestricted physical quotient with the same vanishing residual. Indeed each error in (4) divided by the retained determinant is eventually at most $e^{-N\log N}$, so the true determinant is nonzero and multiplying the quotient error by $N$ still gives zero in the limit. Establishing such masses requires the signed integration over the remaining adjoint fields. These error rates alone do not establish either endpoint sign.
