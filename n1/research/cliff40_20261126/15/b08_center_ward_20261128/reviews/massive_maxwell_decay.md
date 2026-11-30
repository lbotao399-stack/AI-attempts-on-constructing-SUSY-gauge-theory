# The four-dimensional Maxwell coefficient in the positive-mass physical rows

Fix $m=1/2592$, $M=\log(1+m)$, $g^2=K/\log N$, $\beta=4/g^2$, $K>0$. Take the published mesobox refinements with $3\mid N$, $\sqrt\beta\le L\le2\sqrt\beta$ and $N/L$ an even integer. These include the cofinal $N=3\cdot2^j$ with the first power of two $L\ge\sqrt\beta$. Write
$$
 G_4(0)=\int_{[-\pi,\pi]^4}
  \frac{d^4q}{(2\pi)^4\sum_{\mu\;\mathrm{fine\ axes}}4\sin^2(q_\mu/2)} .
$$
For every fixed $0<b<12G_4(0)$ set $k=\log(1+m+b/\beta)$. In the original thermal law, order the two planes in each projected Gram as $(B,E)$ for plus external spin and $(E,B)$ for minus external spin. At $t=N/3+j$, $j=0,\pm1$, each original positive spin Gram satisfies
$$
 0\preceq G_\sigma(t)
 \preceq C_{m,b}\,\frac{g^2 e^{-kt}}N
       \begin{pmatrix}\beta&0\\0&1\end{pmatrix}.                      \tag{1}
$$
The first plane has positive internal temporal spin, the second negative. The same estimate holds at every spatial Fourier momentum. In particular one may take $b=3/2$: strict Jensen applied to $x^{-1}$ gives $G_4(0)>1/8$ since the denominator has mean eight and is nonconstant. The previous [minority susceptibility](critical_spin_susceptibility.md) used $b=1/4$; the [four-direction angular coefficient](../physical_period/signed_temporal_decay.md) gives $4803/10000$ for open-row decay at arbitrary periods. This comparison leaves every original Wilson and Majorana variable integrated.

## Actual positive-mass probabilities of prescribed box defects

Choose $b<b_*<12G_4(0)$. Mark a tiling box when the bottom eigenvalue of its covariant four-dimensional Neumann half-Laplacian is at most $d=b_*/\beta$. The [pure fixed-box Maxwell form](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_maxwell_neumann_edge.md) and the [pure mesobox rank/density estimate (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_quenched_chessboard_review.md) bound the pure Wilson probability of every box marked by $e^{-cN^4}$. Here the constrained form in the rank estimate is just the Neumann form itself: the interior Dirac squares have coefficient zero, the low-subspace mass inequality and Neumann heat diagonal are unchanged, and the fixed-box coefficient is $12G_4(0)$.

This extensive estimate holds in the fixed positive-mass all-antiperiodic sea. Indeed every unitary spin twist has $mI\le\operatorname{Re}D_m$ and $\|D_m\|\le8+m$. On real spin seams the oriented Pfaffian is positive by continuation from large mass, with log equal to $\tfrac14\operatorname{Tr}\log(D_m^*D_m)$. On fields of total Wilson defect $E\le N^4/\sqrt\beta$, its per-site log differs uniformly from the flat per-site value by $o(1)$. To verify this choose any fixed uniform polynomial approximation to the log on $[m^2,(8+m)^2]$. Each closed path in the resulting trace has a fixed plaquette filling and is contractible for sufficiently large $N$. Its mean trace error is at most its filling constant times $\sqrt{E/N^4}$ by the Haar-invariant link chord norm, triangle inequality and the translated square-sum bound. Now remove the uniform polynomial error. The complementary pure event has probability at most $e^{(-\sqrt\beta/2+O(1))N^4}$ by the pure half-stiffness comparison. The uniform operator bound gives an $e^{C_mN^4}$ upper Pfaffian there. These estimates give the same flat per-site exponent for the denominator and, on the low-defect event, for the numerator density. The disseminated event consequently costs $e^{-c'N^4}$ in the positive massive sea. [Pure half-stiffness and path comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_disseminated_lift_cost.md)

The all-antiperiodic Wilson–Majorana transfer has reflection positivity in each axis at this mass. The mark depends only on internal links and is invariant under the reflected box isometry; any unitary seam moved into an open box is removed by a site phase. Apply the [four-axis chessboard inequality to scalar marks](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md). For any prescribed $s$ distinct boxes their joint mark probability is at most $e^{-c's L^4}$. Changing three spatial spin seams multiplies the fixed-field positive Pfaffian by $1+o(1)$ uniformly, from the winding expansion with hopping ratio $(1+m)^{-1}$. The normalized physical measure therefore differs by a bounded density ratio uniformly in the event. For $v$ the total number of marked sites, product expansion of $e^{Cv/\beta}$ gives for every fixed $C$ and every fixed $r>0$
$$
 \mathbb E_{m}\!\left[1_{v>0} e^{Cv/\beta}\right]=O_{m,C,r}(N^{-r}). \tag{2}
$$
For example bound the indicator by the number of marked boxes, expand the remaining product, and use $L^4\ge\beta^2$, $N^4\le e^{K\beta}$. [Fixed-mass spin seams](positive_endpoint_quantitative_window.md#quantitative-comparison-of-the-original-seams-and-pressure)

## Temporal tilt adapted to the original marked configurations

This step uses the original positive Pfaffian throughout. For a temporal bond adjoining a time layer that intersects any marked box prescribe maximum slope $\log(1+m-1/\beta)$; on other temporal bonds prescribe $k$. Write these nonnegative bounds as $k_t$ (eventually $1/\beta<m$). Both bonds adjacent to any marked site use the smaller slope. At most $2v$ bonds of this one-dimensional time circle use the smaller slope. The difference $k-\log(1+m-1/\beta)$ is at most $C_b/\beta$.

For any distributed real temporal logarithms $|h_t|\le k_t$ and any unitary temporal seam, write $D_h$ for the resulting Wilson matrix. Relative to its unitary-phase Wilson matrix the negative change in the Hermitian form is bounded in absolute value on each bond by $(e^{k_t}-1)(\|f_t\|^2+\|f_{t+1}\|^2)/2$: the two temporal spin blocks are orthogonal and their coefficient changes have this common bound. The unperturbed Hermitian part is $m+W$ with $W$ the four-dimensional covariant half-Laplacian. Dropping the crossing bonds of the Neumann boxes gives $W\ge d(I-P)$, where $P$ projects on marked sites. At unmarked sites the diagonal loss is at most $m+b/\beta$. At marked sites it is at most $m-1/\beta$. Thus for some fixed $\eta>0$,
$$
     \operatorname{Re} D_h\ge(\eta/\beta)I\quad\text{on every field}.\tag{3}
$$
The unperturbed four-dimensional $W$ may include the distributed unitary phase: inside each open box it differs only by conjugation by site phases.

For source and sink at circular distance $u\le N/2$, use as diagonal periodic time weight the shortest weighted distance from the source with edge lengths $k_t$. The real bias has $|h_t|\le k_t$ at each edge. Both time arcs between the two sheets have weighted length at least $ku-C_b v/\beta$. Undo the conjugation in (3). For normalized source and sink profiles on their sheets the original inverse amplitude is bounded fieldwise by $C\beta e^{-ku+C_b v/\beta}$ times the product of their norms. The clover profiles are bounded on every field. By (2) the contribution from any marked box to the critically weighted amplitude, uniformly on the two sheets, is smaller than every inverse power of $N$. This argument does not compare a single rare probability with $e^{-bN/\beta}$.

On a field with no marks use $\phi(t)=k\min(t,N-t)$, $D_\phi=e^\phi D_m e^{-\phi}$, $H=\lfloor N/2\rfloor-1$ and $J=\{1,\dots,H\}$. The preceding norm perturbation gives $\operatorname{Re}D_\phi\ge (b_*-b) I/\beta$. Independently, the two temporal squares before and after each time give
$$
 \operatorname{Re}D_\phi\ge 2\sinh k\,1_J\Pi_--(b/\beta)I ,
 \qquad \Pi_-=(I-\gamma_0)/2 .
$$
Indeed on $J$ both incident forward coefficients on this spin are $e^{-k}$; every other coefficient costs at most $e^k$. Take a convex combination with a fixed positive weight $\alpha<(b_*-b)/b_*$ on this second estimate. The resulting lower form is
$$
 H_0=\frac{(1-\alpha)b_*-b}{\beta}I+2\alpha\sinh k\,1_J\Pi_- .
$$
Accretivity yields $\|H_0^{1/2}D_\phi^{-1}H_0^{1/2}\|\le1$. Thus on the two source groups at times in $J$ the squared cost is at most $C_{m,b}(\beta|a_{\rm dominant}|^2+|a_{\rm minority}|^2)$ times the sum of their undivided clover squares.

## Original time sum and products

Use the same momentum on each sheet of $J$ and the conjugate wave at the other mark. The expected squared clover profile norm per sheet is at most $C_mg^2$. Sum the original inverse over every pair of sheets of $J$ and divide by $H$. For a positive separation $u$ the coefficient is $(1-u/H)e^{ku}$ times the projected physical quadratic form, with its fixed exterior spin sign. Restoring the marked configurations for each pair using (2) gives a negligible error after the sum. This also avoids assuming a fixed tiling is invariant under translation by one sheet. Backward separations have factor $e^{-ku}$, so their absolute sum costs $C_mg^2$ by the untwisted massive inverse bound and Cauchy–Schwarz on the two clovers. The coincident and adjacent contributions cost the same fixed bound. At positive disjoint lags the reflected physical Gram is positive. Consequently, in the same plane order as (1),
$$
 0\preceq \sum_{u=3}^{H-1}(1-u/H)e^{ku}G_\sigma(u)
 \preceq C_{m,b}g^2\operatorname{diag}(\beta,1).                      \tag{4}
$$
The mean of $e^{ku}a^*G_\sigma(u)a$ on a symmetric interval about $t=N/3+j$ is at least its central value by its positive transfer sum. An interval of length $cN$ fits where $1-u/H$ is bounded below by a positive constant. This proves (1). Likewise the transfer measure at lag three restricted to energies $E\le k+x$ has matrix upper bound $C_{m,b}g^2(x+N^{-1})\operatorname{diag}(\beta,1)$ for $0\le x\le1$, by summing the lower factors $e^{-(u-3)x}$ in (4).

In particular both independent-history Ward products, divided by $Z_N^2$, are at most $C_{m,b}\beta^2 g^4 N^{-2}e^{-2kN/3}$ in absolute value. Each row is a fixed linear combination of entries of the three original projected Grams, giving this bound before any fitted division. If one of the positive-endpoint signs fails on an unbounded sequence of periods, the [two-spin criterion](positive_endpoint_spin_derivatives.md#one-explicit-sufficient-sign-margin) requires an unbounded subsequence on which the minority-to-dominant amplitude ratio in some spin is at least $1/3$. By (1) the dominant diagonal and the complete projected norm in that spin on this subsequence are also bounded by $C_{m,b}g^2 e^{-kN/3}/N$, with the minority cost. The needed lower comparison of the two actual projected amplitudes at $N/3$ remains open.

## The original physical even and odd transfer sectors

On the same spatial sequence write $\Lambda_+,\Lambda_-$ for the top physical even and odd eigenvalues of the one-step transfer at mass $m$. The adaptive slopes give the spectral result
$$
 \liminf_N\beta\left[\log(\Lambda_+/\Lambda_-)-\log(1+m)\right]
              \ \ge\ \frac{12G_4(0)}{1+m}.                             \tag{5}
$$
For the proof use the same $N,L,\beta$ and temporal period $n=N^6$. The joint mark bound in (2) persists on this rectangle. Indeed cutting the pure Wilson torus into $n/N$ temporal slabs of length $N$ and closing each separately preserves all interior mesobox marks. Only $O(N^3n/N)$ plaquettes change, at log weight cost $O(\beta N^3 n/N)=o(N^3 n)$ for numerator and denominator. On the product pure law the all-marked event costs $e^{-cN^3 n}$ by the cubic result. In the rectangle the massive polynomial trace comparison above still applies, as the shortest side tends to infinity and each fixed closed path is contractible. The pure half-stiffness estimate there follows by the same cutting argument, with per-volume error $O(\beta/N)$. This transfers the extensive all-marked cost to its positive massive all-antiperiodic law. The tiling is even in each axis so the same four-axis chessboard argument bounds prescribed marks. Moving the three spatial seams at fixed mass costs log at most $C_m nN^2 e^{-MN}$ by the spatial hopping expansion, giving a bounded normalized density ratio on the rectangle. The mark count has at most $N^9$ terms, which still gives (2).

For a fixed field let $S=\sum_t k_t$ on its time circle. A temporal seam parameter $z$ distributed on the temporal bonds with logarithms $(k_t/S)\log z$ has the same Wilson determinant as the single seam $z$, by diagonal similarity on choosing a local branch. Its real logarithms lie in the allowed range whenever $|\log |z||\le S$. The imaginary parts change only unitary phases. Thus (3) proves invertibility on this entire annulus. The derivative of the distributed matrix with respect to $\log z$ has norm at most $C_m/n$ because $k_t/S\le C_m/n$. The trace formula bounds the logarithmic determinant derivative by $C_m N^3\beta$. On the unit circle the twist is unitary: $\gamma_5$-Hermiticity gives real determinant and its accretivity at $m>0$ gives positivity. Its winding number and the constant Laurent coefficient of the logarithmic derivative are zero. Cauchy on the two boundary circles bounds each other coefficient, indexed by $j\ne0$, by $C_m N^3\beta e^{-|j|S}$. Integrate these modes on the unit circle, dividing by $j$. The absolute log determinant difference between $z=+1$ and $z=-1$ is at most $C_m N^3\beta e^{-S}$, since $S\ge nM/2$ eventually. Both real Pfaffians have positive orientation, so the absolute difference of their ratio from one obeys the same bound after adjusting the constant. Here
$$
      S\ge kn-C_bv/\beta .
$$
Integrating in the original antiperiodic positive sea and using (2) bounds the odd thermal probability by $C_m N^3\beta e^{-kn}$. It equals half the difference of the two real temporal closures divided by the antiperiodic partition.

For clarity $Z_n=\operatorname{Tr}_{\rm phys}T^n\le\|T\|^{n-1}\operatorname{Tr}_{\rm phys}T$, and the odd trace is at least $\Lambda_-^n$. The [one-step bound and singlet test](positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference) give $\log(\operatorname{Tr}_{\rm phys}T/\|T\|)\le C_m(1+\beta)N^3$. If the top eigenvalue belonged to the odd sector, this would contradict the odd probability bound because $n=N^6$, $k\ge M>0$. Thus $\|T\|=\Lambda_+$ eventually and $\log(\Lambda_+/\Lambda_-)\ge k-O_m((1+\beta)N^3/n)$. Taking the lower limit and then $b\uparrow12G_4(0)$ gives (5). This is a fixed positive-bare-mass physical gap statement.

[Exact adaptive tilt and spin-budget replay](check_massive_maxwell_decay.py)

## A coefficient of five halves from the October Dirac squares

At $m=1/2592$, (1), (4) and the odd-sector conclusion in (5) also hold with **$b=5/2$**, giving $5/[2(1+m)]$ on the right of (5). This uses the measured October coefficient in the actual positive-mass spectral bound.

Use the constrained box form $W+10D_0^*D_0$, dropping crossing bonds from $W$ and retaining only interior rows of the zero-mass Dirac operator $D_0$ in the square. Mark through $b_*/\beta$, now with $b_*=51/20$. To check the pure coefficient, let $W(q)=\sum_\mu(1-\cos q_\mu)$, $D(q)=W(q)^2+\sum_\mu\sin^2 q_\mu$ in the [original constrained coefficient (8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_dirac_maxwell_edge.md). With $v_\mu=1-\cos q_\mu$ the difference $D-2W=2\sum_{\mu<\nu}v_\mu v_\nu$ is nonnegative. The integral correction above $12G_4(0)$ at penalty $10$ equals the nonnegative limiting correction integrand times $10D/(W+10D)\ge20/21$. Its integral at infinite penalty is $b_{\rm pole}-12G_4(0)$. Thus the constrained coefficient is at least
$$
 \frac{12G_4(0)+20b_{\rm pole}}{21}>
 \frac{3/2+20(26057112/10^7)}{21}>\frac{51}{20}.
$$
Here the [original interval replay of the one-loop integral](../physical_period/one_loop_mass.md) gives the lower input. The comparison of the disseminated pure event with the positive massive measure uses the same bounded log approximation as above. The constrained mark has the required reflected symmetry. Under coordinate reversal the Wilson spin representation conjugates $D_0$ by a constant spin unitary (retaining charge with its phase), and reflection permutes the interior rows. Open-box unitary temporal phases are again removable. The joint original mark estimate (2) follows on both rectangles.

Set $a=e^k=1+m+b/\beta$. The slower bound on a bond touching a time layer with a mark is now $\log(1+m-8/\beta)$, positive eventually. In a distributed Wilson matrix $D_h$ with $|h_t|\le k_t$ write $c_{t,s}$ for the positive real Wilson coefficient of the temporal hop from row $t$ in internal temporal spin $s$; its unitary phase is included in the covariant transport. Each spin has precisely one such direction, denoted by $\delta_s\in\{-1,1\}$. Set
$$
 A_{t,s}=a-c_{t,s},\qquad
 J_{t,s}=\tfrac12(A_{t,s}+A_{t-\delta_s,s}).
$$
These are nonnegative, with $A_{t,s}\le a-a^{-1}$ and $A_{t,s}\le2J_{t,s}$. Denote the corresponding diagonal spin multiplier by $J$. Complete each oriented temporal edge into one half the square of the covariant difference of its projected endpoints with coefficient $c_{t,s}$. At each site the leftover diagonal is $m+1-a+J_{t,s}$. The two projected oriented gradients on each unoriented temporal bond together give its full norm square, and the spatial coefficient stays one. Thus on any fine field,
$$
 \operatorname{Re}D_h\ge a^{-1}W+J-(b/\beta)I .                     \tag{6}
$$
The unitary phases in $D_0$ and $W$ below are those of $D_h$. For any vector $f$, the row of $(D_h-D_0)f$ consists of the diagonal $(A_{t,s}-b/\beta)f_{t,s}$ and the same spin's covariant temporal difference times $1-c_{t,s}$. The squared norm of the entire $A$-diagonal term is at most $2(a-a^{-1})\langle J\rangle_f$ by the two bounds on $A$. The sum of all squared oriented temporal differences of the spin projections is $2\langle W_0\rangle_f\le2\langle W\rangle_f$. Here $\langle X\rangle_f=(f,Xf)$. Since $|1-c_{t,s}|\le a-1$, the three-term square bound gives
$$
 \|(D_h-D_0)f\|^2\le 6(a-a^{-1})\langle J\rangle_f
            +6(a-1)^2\langle W\rangle_f+3b^2\beta^{-2}\|f\|^2 .
$$
Use $\|D_h f\|^2\ge3\|D_0 f\|^2/4-3\|(D_h-D_0)f\|^2$ in (6). Eventually $1<a\le1+1/2000$, since $m=1/2592$. The coefficient of $W$ in $\operatorname{Re}D_h+16D_h^*D_h$ is at least $a^{-1}-288(a-1)^2>199/200$, that of $J$ at least $1-288(a-a^{-1})>7/10$, and that of $D_0^*D_0$ is $12$. The scalar loss is at most $b/\beta+144b^2/\beta^2$. In particular retain $(99/100)(W+10D_0^*D_0)$, $W/200$ and $7J/10$. The box term is at least $(99/100)b_*(I-P)/\beta$, where $P$ is the marked-site projector. On each marked site both adjacent coefficients are at most $1+m-8/\beta$, so $J\ge(8+b)P/\beta$. Use $J/2$ for these sites. The strict scalar margins are $(99/100)b_*-b>0$ at clean sites and $(8+b)/2-b>0$ at marked sites. Absorb $144b^2/\beta^2$ in these margins. Consequently for a fixed $\eta>0$ the actual matrix on every field satisfies
$$
 \operatorname{Re}D_h+16D_h^*D_h\ge Q,
 \qquad Q=W/200+J/5+(\eta/\beta)I .                                 \tag{7}
$$

For completeness (7) bounds the inverse even when the unmodified Hermitian part alone is insufficient. The zero-mass Wilson matrix is a sum of four covariant first differences on complementary spin projectors, so $\|D_0 f\|^2\le C\langle W\rangle_f$. The preceding difference estimate then gives $\|D_h f\|\le C\|Q^{1/2}f\|$. The form $Q$ has bounded operator norm. Hence $\|Q^{1/2}(I+16D_h)f\|\le C'\|Q^{1/2}f\|$. Apply (7) as
$$
 \|Q^{1/2}f\|^2\le\operatorname{Re}((I+16D_h)f,D_h f)
       \le C'\|Q^{1/2}f\|\,\|Q^{-1/2}D_hf\|.
$$
This gives invertibility and $\|Q^{1/2}D_h^{-1}Q^{1/2}\|\le C'$. In particular $\|D_h^{-1}\|\le C\beta$ for every allowed distribution of the slopes. On a clean field and inside the increasing part of the time tent, $J=(a-a^{-1})\Pi_-$, so the same inverse has the two source costs $C_m\beta$ and $C_m$ used for (1) and (4). The weighted-distance and logarithmic-twist arguments elsewhere use just the $C\beta$ bound, and reducing the slow slope costs at most $C_b v/\beta$ in their exponents as before. This proves the claimed replacement by $5/2$ in the original Ward bounds and the true even–odd gap.

## The complete one-loop coefficient for nonnegative masses tending to zero

On the same mesobox refinements take any $m_N\ge0$ with $m_N\to0$. For each fixed $0<b<b_{\rm pole}$ set $k_N=\log(1+m_N+b/\beta)$. The original projected Grams and the top even and odd physical transfer eigenvalues satisfy
$$
 \begin{aligned}
  0\preceq G_\sigma(N/3+j)&\preceq
       C_b\,\frac{g^2 e^{-k_N(N/3+j)}}N
       \begin{pmatrix}\beta&0\\0&(m_N+b/\beta)^{-1}\end{pmatrix},
                  &&j=0,\pm1,\\
  \liminf_N\beta\,[\log(\Lambda_+/\Lambda_-)-\log(1+m_N)]
     &\ge b_{\rm pole}>26057112/10^7 .
 \end{aligned}                                                        \tag{8}
$$
The plane order in the first inequality is that of (1), at any spatial momentum. At the tested endpoint $m_N=12/(25\beta)$ this gives
$$
 \liminf_N\beta\log(\Lambda_+/\Lambda_-)\ge 12/25+b_{\rm pole}>30857112/10^7 .
$$
Both plane bounds then have the same power of $\beta$. The signed numerator and fitting determinant at this mass still require a comparison of the two plane amplitudes. [Original running endpoint](../physical_period/running_time_orbits.md)

Choose $b<c_*<b_*<b_{\rm pole}$ and a fixed finite penalty $\lambda$ whose constrained Wilson–Maxwell coefficient exceeds $b_*$. Mark boxes at threshold $b_*/\beta$ for the internal $W+\lambda D_0^*D_0$ form. [Constrained Maxwell coefficient (8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_dirac_maxwell_edge.md)

### Positive masses with $\beta m_N\ge1$

On the cube the [disseminated-event comparison (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_disseminated_lift_cost.md) applies to the actual positive Pfaffian at $m_N\to0$. On the rectangle of time length $n=N^6$, the same cut into length-$N$ slabs used for (5) preserves all marks and costs $O(\beta nN^3/N)$ in the log pure weights. The pure all-mark event still has negative extensive rate. For the absolute numerator the clipped log trace comparison in the cited source uses only fixed contractible hopping words, $m_N\to0$ and convergence of the flat clipped Riemann sum as the shortest side tends to infinity. The high-action complement obeys the rectangular half-stiffness bound obtained by the same cuts. Sending the clip to zero gives the same free log Pfaffian per site as on the cube. For the all-antiperiodic (A) denominator the common slice transfer normalization gives
$$
 Z_{\rm A}(n)\ge Z_{\rm A}(N)^{n/N}
                    (\|T\|/\operatorname{Tr}T)^{n/N}.
$$
Indeed $Z_{\rm A}(n)\ge\|T\|^n$ and $Z_{\rm A}(N)\le\|T\|^{N-1}\operatorname{Tr}T$ in transfer normalization. The singlet trial and the canonical one-slice bounds give $\log(\operatorname{Tr}T/\|T\|)\le C(1+\beta)N^3$ uniformly on this compact mass range, also with antiperiodic spatial signs. Any common per-step scalar cancels. Combining with the cubic pressure and the pure rectangular cut bounds costs $O((1+\beta)/N)$ per site. The extensive marked estimate and hence the four-axis chessboard estimate hold on both rectangles. Changing the three spatial fermion seams costs at most $C nN^2 (1+m_N)^{-N}/[1-(1+m_N)^{-1}]$ in the log by the spatial hopping expansion. This is $O(nN^2\beta e^{-N/(2\beta)})$ since $\beta m_N\ge1$. Therefore (2) holds in the actual positive physical probability with uniform constants. [One-step normalization and singlet trial](positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference)

Write $a=e^{k_N}$. Use the fast slope $k_N$ except on the temporal bonds incident to a layer meeting a mark, where the maximal slope is $\log(1+m_N-1/(2\beta))$. Both slopes are positive. Their difference is at most $(b+1/2)/\beta$ and their ratio is bounded uniformly: for large $N$ the slow slope is at least $(m_N-1/(2\beta))/2\ge m_N/4$, and $k_N\le(1+b)m_N$. Put $2\lambda$ in place of $16$ in the augmented form (7). The bound on $D_h-D_0$ and $\|D_hf\|^2\ge\|D_0f\|^2/2-\|(D_h-D_0)f\|^2$ leave coefficients at least
$$
 a^{-1}-12\lambda(a-1)^2,\qquad
 1-12\lambda(a-a^{-1}),\qquad \lambda
$$
on $W,J,D_0^*D_0$ respectively, with scalar loss $b/\beta+6\lambda b^2/\beta^2$. The first two coefficients tend to one. Choose $0<\theta<1/4$ with $(1-2\theta)b_*>b$. On marked sites both incident spin coefficients are at most $1+m_N-1/(2\beta)$, giving $J\ge(b+1/2)P/\beta$. Choose $b/(b+1/2)<\rho<1$. Retain $(1-2\theta)(W+\lambda D_0^*D_0)$, $\theta W$, and $[\rho+(1-\rho)/2]J$ eventually. Spending $\rho J$ on marked sites gives the two strictly positive margins
$$
 (1-2\theta)b_*-b,\qquad \rho(b+1/2)-b .
$$
They absorb $6\lambda b^2/\beta^2$ and leave (7) with $Q=\theta W+(1-\rho)J/2+(\eta/\beta)I$ for some fixed $\eta>0$. The bounded congruence proof now uses $I+2\lambda D_h$ with uniform constants. Thus the full inverse costs $C_b\beta$ on every field. On a clean field the increasing tent arc has $J=(a-a^{-1})\Pi_-$ and $a-a^{-1}\ge m_N+b/\beta$. The two squared source costs there are $C_b\beta$ and $C_b/(m_N+b/\beta)$. On a marked field the adaptive distances in (3) lose at most $2(b+1/2)v/\beta$ in the exponent. Equation (2) makes the integrated marked error after multiplication by $e^{k_Nu}$ smaller than every inverse power of $N$.

For the temporal annulus, $S=\sum_t k_t\ge nk_N-2(b+1/2)v/\beta$ and $S\ge n/(4\beta)$. Since $\max_t k_t/S\le 4(1+b)/n$, the determinant derivative in the proof of (5) costs $C_bN^3\beta$ uniformly. The odd probability is at most $C_bN^3\beta e^{-nk_N}$. The trace error in the energy is $O((1+\beta)N^3/n)=o(1/\beta)$. This proves the second line of (8) on this range by $b\uparrow b_{\rm pole}$ after taking the lower limit.

### Masses $0\le\beta m_N\le1$, including zero

Use the original local scalar mass addition $hP$, where $h=(c_1/\beta)/(1+\lambda c_1/\beta)$ with fixed $c_1/4>b_*$. The [signed comparison (2)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md) holds uniformly on this positive range. Indeed the contact identity there has the additional $m_N I$ and the square contributes $2m_N W+m_N^2 I\succeq0$. The operator $I+\lambda D_{m_N}$ stays bounded and its real part is at least one. The extensive pressure proof just cited applies to $m_N\to0$ of either sign and to the box increment $h=O(1/\beta)$. The two fully disseminated marks, without and with the increment, still cost $e^{-cN^4}$ including their scalar determinant factor. The positive lifted density equals the original off all marks and dominates the absolute original everywhere. Under the positive lifted all-antiperiodic probability the bound for any $s$ prescribed marks on the cube or the $n=N^6$ rectangle is
$$
 q^s(1+2q)^{M-s}/[1-((1+2q)^M-1)],\qquad
 q=e^{-c L^4},\qquad M=nN^3/L^4 ,
$$
using $n=N$ for the cube. For the rectangle use the seam-bilinear expansion in the [long-box proof](../physical_period/subpole_winding.md#the-volume-of-the-marks-under-the-lifted-density). Its all-marked slabs cost at most $(C\beta)^j$ per $2j$ inserted rows at the original mass by the same contact bound. At the shifted mass their inverse costs at most $(m_N+h)^{-1}\le C\beta$. The number of seam bilinears is $O(nN^3/N)$ and the one-step transfer ratio retains its uniform compact-mass bound. These give log error $O((1+\beta+\log(1+\beta))nN^3/N)$ before the four-axis chessboard inequality on the rectangle. Because $L^4\ge\beta^2$, $hL^4=O(\beta)$ and $M\le N^9$, the lifted probability satisfies $\mathbb E_{\rm lift}[1_{v>0}e^{Chv}]=O_r(N^{-r})$ for every fixed $C,r>0$.

Set $\alpha=\log(1+m_N+c_*/\beta)$. For the tilted lifted Wilson matrix $B$ and all allowed temporal slopes the [lifted Wilson form and bounded congruence, (2)–(3)](../physical_period/subpole_winding.md#the-lifted-wilson-form-under-a-real-tilt) now use
$$
 m_N-(e^\alpha-1)=-c_*/\beta,\qquad
 \|B-D_0\|\le C/\beta .
$$
They give a uniform $\|Q^{1/2}B^{-1}Q^{1/2}\|\le C$ with $Q=\theta W+(\eta/\beta)I$ for smaller fixed $\theta,\eta>0$. Indeed $\operatorname{Re}B+\lambda B^*B$ retains $1-O(\beta^{-1/2})$ of the constrained form, plus $hP$ with scalar error $O(\beta^{-3/2})$ beyond $-c_*/\beta$. The unmarked and marked scalar margins are strict. The same axis estimate bounds the change of each real spatial seam in the lifted log density by $C\beta nN^2 e^{-cN/\beta}$ on both geometries. The determinant prefactor of the lift is common. Hence the lifted mark bound holds in the physical seam, and $1\le Z_{\rm lift}/Z_{m_N}\le1+O_r(N^{-r})$ by equality off the marks and absolute domination thereon.

For each marked source–sink pair use the [bordered determinant identity and minimum-modulus division, (3)–(4)](../physical_period/signed_temporal_decay.md#removing-the-mass-corrections-in-a-bordered-determinant) with $hP$. The one-site squared $Q^{-1/2}$ cost is uniformly bounded by the four-dimensional heat diagonal. A general normalized sheet costs $C\beta$ squared. The resulting *undivided* original cofactor, divided by the positive lifted Pfaffian at that field, costs at most $C\beta e^{-\alpha u+Chv}$ for bounded sheet profiles. The extra positive scalar in the lifted density is at least one. Integrating on $v>0$ thus gives a superpolynomially small error after multiplication by $e^{k_Nu}$, including at original Pfaffian zeros. On $v=0$ the weighted original inverse costs $C\beta$. For $\beta m_N\le1$ one has $\beta\le(1+b)/(m_N+b/\beta)$, which gives the stated second-plane bound on this range.

For the two temporal closures on the long rectangle apply the [minimum-modulus removal of the mass addition and parity projection](../physical_period/subpole_winding.md#spin-closures-and-the-parity-projection) with this same $\alpha$. Its determinant derivative costs $C_b N^3\beta$. Shrinking the annulus by $(c_*-b)/(4\beta)$ leaves logarithmic width at least $nk_N$ when the shrink and the slope are both multiplied by $n$. The restoration at both real closures costs $e^{C(1+hv)}$, whose lifted expectation is uniformly bounded. The original odd probability is therefore at most $C_b e^{-nk_N}$ after taking the half-difference of the two real closures and dividing by the original thermal vacuum. The same trace comparison and $b\uparrow b_{\rm pole}$ give the second line of (8) down to zero mass.

### The original positive physical time sum

On both mass ranges the undivided clover profile squared norm per sheet has original mean $O(g^2)$ by the positive plaquette energy bound, including $m_N=0$ by nonnegativity and the positive vacuum. The normalized spatial Fourier phases have the same modulus. [Original absolute law and plaquette energy](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md)

Take two disjoint time blocks of $\ell=\lfloor N/24\rfloor$ sheets inside $J$, their first sheets at $2$ and $2+N/3+j$. All differences are positive disjoint lags on the increasing arc. Use the same plane direction in each block. On clean fields the weighted block-to-block inverse estimate and Cauchy–Schwarz on the two source norms give an upper bound
$$
 C_b g^2\ell\,[\beta |a_{\rm dominant}|^2+
                    (m_N+b/\beta)^{-1}|a_{\rm minority}|^2]
$$
for their expected amplitude. Restore all marked pairs using the preceding weighted bounds before invoking translation symmetry. The physical transfer gives a positive sum of exponential functions of the lag in each quadratic form of $e^{k_N u}G_\sigma(u)$. Its triangular average on the $\ell^2$ pairs, symmetric about $N/3+j$, is at least its value at that time by convexity. Dividing by $\ell^2$ gives the first line of (8), uniformly across both mass ranges.
