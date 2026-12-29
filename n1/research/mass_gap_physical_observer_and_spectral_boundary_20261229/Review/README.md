# Independent review of packets 07, 09 and 10

**Review of the original notes.** Retain the finite results of 07 and 09. Revise the summary and the tie comparison in 10 before incorporation. I found no failure of the fixed-threshold equivalence, the two occupancy constants, or the physical derivative estimate with its defect retained. The principal risk is using those results as a bound for the full selected source family.

The public snapshot is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. Bracketed IDs refer to [SOURCES.tsv](SOURCES.tsv). The review predates the revisions. Its line numbers refer to the initial notes. The three published notes incorporate the corrections below. All additional arguments below are mathematical review arguments, outside the archived Lean reports.

| Packet | Result available on the original finite regulator | Input still needed |
|---|---|---|
| 07 | Exact criterion on the literal $D^*D$ for any supplied retained map $B$, including the original $B_{s,N}$ on one history | Same-history matching and cost bounds in the original units, or a justified weighted error for the required sources |
| 09 | Two regular one-mark bounds for the actual four phases, a fixed-regulator limit and a finite translation estimate with $Z_0$ | Uniform control of the normalized moving-cutoff error and the remaining signed, singular and contact contributions |
| 10 | A signed scalar response estimate for physical adjoint directions with explicit defect, flat-field estimates and a conditional transport bound | Integrated defect, individual label variation, gauge and endpoint costs, coverage and all required source identifications |

The frozen obligations [S1–S6] require regular kinetic control and the original low family with contacts on the selected trajectory. The more recent maps [S7–S9] leave unrestricted estimates open. In particular [S10–S11, B7–B8] allow a positive all-low limit under the cited hierarchy. A vanishing approximation error is compatible with this fact. Absolute disappearance of that whole contribution would contradict it.

## Findings and objections

### 1. Packet 10, lines 7–10 and 242–248 — the generator matters

**Required correction.** A reducible background admits a parallel choice of generator. The displayed defect need not vanish for the generator in the question. At identity links on an even lattice take $L_z=(-1)^{z_1}\sigma_3/2$. Then $Q_{z+e_1}=-Q_z$, so $\|[T_1,Q]\|_1=2\|Q\|_1>0$ despite flatness. The AP sign cancels upon multiplying by $T_1^*$. This refutes the unrestricted summary, leaving (3) intact. Choosing a different direction at each field would also require a new invariance proof for (12).

**Replace 7–10 with**

> For each physical adjoint direction the signed far response satisfies (3), with a trace term and the covariant defect of the chosen generator. The defect vanishes exactly when that generator is parallel along every link. Admitted Cartan fields, including curved ones, have such a direction along the common Cartan axis.

**Check of (3).** In the literal stencil [U1, C1–C4], set $P_\pm=(1\pm\gamma_\mu)/2$. The axis part inside the grading is $1-P_-T-P_+T^*$. Hence
$$
 X=\frac{i}{n}\Gamma(-P_-T+P_+T^*),\qquad
 Y=\frac{i}{n}\Gamma(-P_-QT+P_+T^*Q),\qquad
 Y-QX=\frac{i}{n}\Gamma P_+[T^*,Q].
$$
This fixes the side of insertion. The scalar phase preserves every switch norm. The frame bounds give $1-30/40\le H_s^2\le 1+48+30/40$ in form order. The phase ratio on the wrap is unchanged, giving a periodic inserted trace even for nonparallel on-site $Q$. Use the scalar path only for this periodic comparison.

The compactly supported sign extension has fixed moments. For the test extension the log formula at lines 169–170 applies before the outer cutoff, or where that cutoff is one. Its outer transition has bounded derivatives since $f(1)$ was subtracted. The dyadic derivative estimates thus give $M_j(f)\lesssim_j\eta^{-j}$ for $j\ge1$. Duhamel insertion at the sign layer gives $\|Y_A-QX_A\|_1\lesssim E_Q/n$ and $\|[A,Q]\|_1\lesssim E_Q$. At the test layer the costs are $O(E_Q/(n\eta))$ and $O(E_Q/(n\eta^2))$. The unnormalized trace absorbs these by $|\operatorname{Tr}Z|\le\|Z\|_1$. In (6a) orthogonality of the two spin blocks gives $\|Y\|_2=\|Q\|_2/n$. Four copies of phase speed $2v_j$ give $16\sum v_j^2\le\|V'\|_2^2\le4\|Y\|_2^2$. The factors in (2) and (6a) are consistent.

**Replace 169–170 starting at “Outside” with**

> For the original primitive $f_0$ in §1, $f_0(s)-f_0(1)=\log(x+(1-x)s^2)$ for $|s|\ge2\eta$. In the compact extension $f=\chi(f_0-f_0(1))$, all derivatives falling on the fixed outer cutoff cost $O_j(1)$.

**Insert after 545**

> The scalar twist enters through an unsigned forward hop in `apForward`, which inserts the original seam once. The auxiliary trace is periodic. In `signed_remainder` the derivative bound and the difference between the physical far sum and the inserted derivative are inputs to the estimate. For order $k\ge1$ in (3) use Lean index $k-1$. The analytic argument in §§2.1–2.2 supplies these bounds for the literal stencil. The algebra-norm lemmas do not by themselves supply the trace-ideal estimate.

Relevant statements are `APSeam` 55–69, `WilsonProbe` 59–100, `SignedProbe` 51–62, `TwistCancellation` 48–52, `Duhamel` 47–67 and `FourierDefect` 21–45. Module names here and below omit the packet prefix.

### 2. Packet 10, lines 456–463 — freeze the terminal mask at a tie

**Required correction.** The closed cut at time zero includes both doublets. If the mask is evaluated anew at each endpoint, the change is $-V_+(0)+O(t)$, with a nonzero jump. The first-order comparison used by `stationary_mask` acts on the weight difference with one terminal mask. The explicit branches and the even vacuum support that comparison [U1, U5, C5, `APExchange` 17–29, 46–61].

**Replace 456–463 with**

> Fix the ordered labels and evaluate the closed mask $c\le\sin(\pi/(2n))$ at terminal time $t>0$. It selects the lower doublet. Apply that same mask to both weights. Its increment is $V_-(t)-V_-(0)=v t+O(t^2)$ with $v=V_-'(0)>0$, whereas the increment of $V_-+V_+$ is $O(t^2)$. Both initial doublets have the same weight, so the choice of tied labels is immaterial. Equivalently compare $t$ with $2t$ for small positive $t$. This rules out a pointwise bound by any fixed multiple of the absolute change of the sum. It leaves the integrated estimate open.

**Insert after 506**

> In `quarter_transport` take $F(t)$ to be half the sum of the two integrals of $\sum_j(m_j\circ\phi_{\pm t})W_j$ against Haar. The two fixed-time bounds give $\Lambda\le F(t)+tD_{\rm lab}/2$ for $0\le t\le T$. The symmetric coverage hypothesis gives $\int_0^T F\le T[\rho(M-B)+B]$.

This supplies the precise conversion to the one-sided theorem in `LabelTransport` 28–45. The zero signed integral is required on the whole space before restriction. The derivative of $b_j$ in (1), the gauge derivative at 522–524 and any jumps of discontinuous marks must all remain.

### 3. Packet 10, lines 345–411 — units of the endpoint cost

**Scope clarification.** The flat estimate checks out on the chosen lift. In the Fourier sum, the surviving frequencies are $n\ell$. The factor $n^4n^{-L}\eta^{4-L}$ gives (7) after summing $|\ell|^{j-L}$. Removing the resonant labels at $\eta=\kappa/n$ and integrating the log derivative back to the AP grid gives (8). The discarded label is fixed across each differentiation. There is no claim of smooth periodic relabeling across cube faces. The factor $q_*=b/n$ is a chosen scale. The original charged factor obeys [B3–B6].

**Insert after 411**

> At the original charged normalization $q_N$, still dividing by the flat reference $P_*(0)$, multiply (9) and both costs in (10) by $(n q_N/b)^2$. The jump then has order $(nq_N)^2 b^2$ and the optimal peak derivative cost has order $(nq_N)^2 b^2/\delta$. At fixed period $d$ the cited height estimate gives $nq_N\asymp d/(1+N)$. An original Haar average would additionally require the true density, support mass and denominator.

### 4. Packet 07 — the iff ends before the finite-window estimate

**Accept the exact statement.** [A1–A3] give the same $H$, the closed lower cut $q=q_0^2$ and the full output normalization. With $F=BE$, use $e_i=\tau$ on excluded coordinates. For $x\in\ker F$, $Ex$ is hidden, and every hidden regular vector arises this way. The excess is $\|Rx\|^2-\|Lx\|^2$ at $\mu=\tau$. The contraction $Rx\mapsto Lx$ on $R(\ker F)$ extended by zero gives a simultaneous linear minimizer of the residual by orthogonality. Its output preimage may be nonunique. Matching annihilates every regular equality image. In particular, if $Bf_l=Bf_t$ with $q\le\lambda_l<\tau=\lambda_t$, then $f_l-f_t$ violates the bound even with a positive scalar output Gram. Conversely an isolated observed low image outside the high range cannot be completed after removal of the equality image. A pseudoinverse price alone would miss infeasibility.

See `ActualOverlap` 21–68, `RegularEnergy` 20–26, 91–118, `SingularGram` 26–66, `OptimalDual` 43–99, `SpectralRows` 55–122, `BufferedSchur` 62–110 and `ActualWindow` 22–40. The shell estimate is necessary for the same row family. The strict alias obstruction in `AliasObstruction` 19–26, 67–76 uses actual linear relations modulo the equality image.

**Replace 160–162 with**

> For $q\le\lambda_i<\tau$ reproduce the weighted low coordinate. On regular indices with $\tau\le\lambda_i\le\mu$ impose zero. The exact mass test is necessary and sufficient at $\mu=\tau$. The finite-window budget remains only sufficient even at $\mu=\tau$, since it also bounds the tail above $\rho$ and replaces the projected norm by an output bound.

For a finite algebra check take $H=\operatorname{diag}(1/4,1)$, $B=(1,1)/\sqrt2$, $q=1/8$, $\tau=\mu=1/2$, $\rho=5/8$ and output norm constant one. The kernel energy quotient is $5/8$. For the unit low test, matching forces $z=(1/2,1/2)$, so $J=1/2$ but the sufficient budget asks for $1/2\le3/8$. Here the output norm estimate is exact. The strict loss comes entirely from the tail relaxation at $\rho$. This example makes no assertion about a lattice draw.

**Replace 194–196 through “set $S$.” with**

> Use a measurable exceptional set $S$ and a nonnegative measurable weight $M$. For the ordered source choose the preweight history law with the stated Haar marginal and take $M=|g\,\mathrm{fieldWord}/Z_0|$, or a proved measurable majorant including every required mark. Keep the same weight on both sides. Include all histories lacking the designated certificate in $S$.

The history density [A9] is complex. Using it directly as a nonnegative weight or weighting an already reweighted vacuum again would change the estimate. The failure set is measurable by compact exhaustion of the incidence relation. The estimate needs measurable matrix data and no measurable minimizer [`FailureBorel` 28–71, 95–144, `WeightedHistory` 20–38]. The last-digit bijection is an input in `EndpointWeights` 13–19. The physical specialization follows from [A4–A6] with original root frames, winding signs and $B=e^{W/2}b^{3/2}P$. The contraction and the local inertia comparison already have predecessors [A4, A7–A8]. The new exact test still needs the history budgets [`PhysicalObserver` 41–55].

### 5. Packet 09 — a puncture belongs to one cut

**Accept (1)–(5) for the stated regular graph.** On an admitted invertible field [U1–U5], Kramers multiplicity and conjugation give four microscopic slots per factor in the sorted $4j$ list. At $c=1$ all four signed values are zero. At $0<c<1$ there are two of each sign. Thus $gp_0t_i^2=q_N^2gM_{j(i)}^2$ and $\mathbb E_0\operatorname{Tr}(R^2\mathbf1_I)=4\Lambda_N(I)$ for a height mask. The phase overlaps group by **signed** eigenspaces of $R$ before applying the near predicate. Summing both signs first would change that predicate. Distinct-height projectors enter the physical bin definition [A2, B1–B5]. This graph remains a positive auxiliary estimate for a component of the error.

The Lean program reads actual sorted energies and actual phases [`Native` 19–33, 91–105, 126–173, `NativeNear` 17–59]. It bounds an arbitrary unitary with the supplied signed list. The spectrum-to-Pfaffian identification and the existence of the physical frame use [U3–U5]. Membership in a cut is existential, so an edge crossing several cuts is counted once. Four phases, two unit row/column charges and four slots give 32. At $0\le\kappa\le1/3$, transferring an endpoint costs at most four times its partner, giving $32(1+4)=160$ [`Near` 16–25, 121–137, 176–182, `Puncture` 19–54, 76–103]. Neither bound authorizes deleting a contact, including a saturated singular coefficient in $p_0 R^2$, or summing a fresh copy of the edge for every intervening cut.

**Replace 75–78 with**

> over these edges and phases, counting each ordered edge once per phase even when it crosses several cuts. Call the sum $F_\kappa(V)$ and its supremum over all unitary frames with the signed list fixed $F_\kappa^*$. For a physical eigenframe let $P_t$ denote the spectral projection of $R$ at signed value $t$. Grouping the equal signed eigenvalues $t,u$ gives the squared Hilbert–Schmidt norm $\|P_t\Phi_\nu P_u\|_2^2$ as the phase factor for that block. The same height may carry two different signs.

**Insert after 101**

> A height equal to one cut can be in the punctured strip of a different cut. Taking the union of the individually punctured strips is essential. Removing every boundary height from the union, or truncating the second selector to the active side, can lose a physical edge.

**Physical check of this objection.** Use the flat family of 10 §3 with even $n\ge4$ and $\alpha=(\pi-r,\pi,\pi,t)$ for small fixed $r>0$ and small $t>0$. The plaquettes are identity. On charge $+1$ take
$$
 p_\pm=(-r,0,0,\pm\pi+t)/n .
$$
The fourth phase sends the lower momentum $p_-$ to $p_+$. Put $A=1-\cos(r/n)$ and $B=1-\cos p_4$. Then $2c^2=1+(A+B-1)/\sqrt{1+2AB}$ increases strictly with $B$ here, since $A+B<1$. Thus $0<c_-<c_+$. These two heights exhaust the lowest cluster by continuity from $r=t=0$, where every other momentum has strictly larger $\sum(1-\cos p_i)$ and hence larger height by the bound at 10 lines 441–444. The opposite charge has the same heights by inversion. The field is regular.

On either momentum the positive projector of $R$ is $(1+\gamma\cdot u_\pm)/2$ with $u_\pm=\sin p_\pm/|\sin p_\pm|$, by inversion of the flat symbol [U1, C1, C5]. The phase block has squared Hilbert–Schmidt norm $1+u_-\cdot u_+>0$ by the Clifford trace identity. The shared nonzero first component rules out antipodal directions. For any sufficiently small positive width choose $t$ still smaller so that the two positive eigenvalues satisfy the strict near test. Freeze this field and the cuts. With sole outer cut $c_-$, the active part of the punctured strip is empty, yet the edge contributes. With internal cut $c_-$ and outer cut $c_+$, removing all cut heights leaves the strips empty by separation from the rest, yet the edge still contributes. This is a pointwise check on the original AP operator. It gives no lower bound on the measure of boundary atoms.

As a scalar check, $n=4$, $r=\pi/4$, $t=\kappa=10^{-3}$ give $c_-\approx0.397347$, $c_+\approx0.397571$, relative signed separation $0.00047335$ and squared phase overlap $0.14147$. The upper strip ends below $0.399$. The other charged momenta have at least one component of absolute principal angle $\ge(2\pi-r)/4$, and the neutral grid has $W\ge4(1-\cos(\pi/4))>1$. The lower bounds in 10 lines 441–444 separate the remaining heights by a wide margin. The argument above is independent of rounding.

**Differences and limits.** In (2) the positive losses in a product are bounded with all spectators at the starting field. In (3) the diagonal term contributes $2EP^2$ once and the off-diagonal terms use ordered marks. The two factors in (4) are the visit count and the entire variation envelope of the same sorted label. In (5) the translations act on product Haar, and the weight travels inside the integral [U2, U6–U8, `Cofactor` 158–168, 209–266, 275–288, `Orbit` 18–54, 98–108, 126–171, `NativeBudget` 14–35, 48–86]. A visit estimate restricted to the starting active labels would miss later arrivals. The cap and measurable-minorant proof establish the fixed-regulator limit [`NativePuncture` 97–151]. Normalization uses the positive fixed $Z_0$ [U4].

**Optional insertion after 139, analytical strengthening**

> For the edge sum itself, the fixed-regulator limit is uniform over finite cut lists. At a regular field let $h$ be the minimum of $|t_i-t_l|/\sqrt{t_i^2+t_l^2}$ over pairs of unequal heights, with default value one. This minimum is positive since $q_N\sqrt{1-c^2}/c$ is strictly decreasing for $0<c\le1$. Every crossing has unequal heights. Hence for any cuts and any frame the sum is at most $32q_N^2g\,\mathbf1_{h<\kappa}$ by the first bound. Set $h=1$ elsewhere. This measurable bound tends to zero in Haar integral by domination at fixed regulator. The assertion concerns the edge sum. The moving punctured selector need not become empty, and the argument gives no uniformity in the regulator.

## A conditional way to combine 09 and 10

Use the same fixed physical cut list, $0<\kappa\le1/3$ and the original $q_N,Z_0$. For the punctured selector take a smooth $0\le b\le1$ in physical height equal to one on **all** closed strips, including the high neighbor of the outer boundary, and zero near zero. This is possible since the smallest cut is positive. To use the far split also require the upper end of these strips in lattice units to lie strictly below $\eta$, leaving room for the smooth support inside $c<\eta$. On even components put
$$
 W_j=\frac{q_N^2}{Z_0}g\, b(c_j/a)\,(1-c_j^2)\prod_{k\ne j}c_k^2,
 \qquad m_j=\mathbf1_{j\in J^\circ}.
$$
Set the weights to zero off gauge support and on odd mass-parity components. At a singular even field a positive marked height leaves a zero spectator, while a zero marked height is killed by $b$. Thus these smooth-test weights agree with the required regular read after masking, including its zero extension. This avoids differentiating an invertibility indicator. The sorted labels are locally Lipschitz on the gapped neighborhood as in 10 lines 512–523. Use a fixed Haar-preserving flow and the exact coverage, integrability and bad-mass hypotheses of (12). In its notation,
$$
 \frac{K^2}{Z_0}\int F_\kappa^*\,dH
 \le 160 K^2\left[\rho M+(1-\rho)B+\frac T4 D_{\rm lab}\right].
$$
Indeed the integrated right selector of 09 (1) divided by $Z_0$ equals $\int\sum_j m_jW_j\,dH$ before the factor 160. Apply (12) with that terminal mask. The derivative cost includes the gauge derivative, both test transitions, the near ordered cofactors and the defect in (3). No bound on their sum along a selected sequence follows here. This composition concerns only the regular graph and preserves the physical denominator.
