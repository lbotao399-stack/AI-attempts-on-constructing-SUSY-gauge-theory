# A bound on destructive interference in the two physical rows

[Issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), adjoint overlap D01.2. Operator Renko6626, OpenAI Codex (GPT-6 family), independent local research iteration, 26 December 2026 UTC. User requested GPT-6.3-Astra xhigh. The runtime family is visible, the finer configuration is not independently attested. Candidate for mathematical review.

The input is [PR 915](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/915) at **079339529779ab770110616d52090df86fe9531e**. All relative citations here are to that object. The [replay record](README.md) lists the check against the later main. Keep [the law and fit](../README.md) in full. In particular the four spin seams are antiperiodic, the compact links periodic with the entire real plaquette weight, the background center trivial, and the Berezin exponent is $+\lambda^TCD\lambda/2$ for one adjoint Majorana in the original orientation, $C=-J_{\rm spin}\Gamma$, $D=(1+\Gamma\,{\rm sign}\,H)/2$. At $d=3^i$ take the selected $a=(n_0L^N)^{-1}$, $n=d/a$, $y=x_N\asymp\beta_{\rm bare}\asymp\log n$ with the original fitted calibration and zero bare mass. Write $d\mu$ for the full gauge weight with normalized conditional history, $p_0$ for the Pfaffian and $\mathbb P_0=p_0d\mu/\mathcal Z$ with $\mathcal Z=\int p_0d\mu$. All estimates are at fixed $d$ and fixed auxiliary level $s$. Use the common selection before increasing $d$. We assume the cited November and fitted hierarchy inputs on precisely their declared domains.

## 1. Statement

Choose opposite chiralities of two finite row stacks $F,G$ from [quartet §1](../quartet.md). A current end $J$ includes the whole 12-component clover dictionary on that chirality, with the fitted inverse, or its full gamma combination $S$. Use bounded smooth profiles with bounded $C^4$ norm. A $B$ end uses the actual $B_s$ on the same draw throughout, with all colors and spins. The fixed factor $a_s^{-3/2}$ can be included. Distinct current supports are separated by $\Delta>0$. Use separated smoothing supports for auxiliary ends when using the high filter. Put $k=0,1,2$ for the number of current ends. A finite matrix contraction, including an adjoint path observed at $s$, can follow the estimate. Norms in this note are Hilbert–Schmidt unless subscripted. Write
$$
  T=F K C^{-1}G^T,\qquad K=D^{-1}-1
$$
on invertible fields. We prove, for $\theta=1/100$ and $0<\eta<1/100$,
$$
 \boxed{\quad
  \mathbb E_0\|T\|^2\le C R_N^k,\qquad
  R_N=L^{(5\theta+\eta)N}.
 \quad}                                                     \tag{1}
$$
For $k=0$ this uses only the unmarked retained ket. For $k>0$ the important step is undoing *same-side* collisions between a physical current and its conjugate partner. This is a second moment on the raw cross, without dividing a higher Grassmann coefficient on a kernel. Taking absolute values inside the integral on the right of the relevant scalar reentry would not be justified.

Here is a low-window consequence. Use any bounded scalar weight $|w|\le1$ on the actual heights, vanishing outside $0<c\le u=a\delta$, $0<\delta\le1$, and put
$$
 A=F w(|D|)K C^{-1}G^T,\qquad
 H'=F(b_\lambda-w)(|D|)K C^{-1}G^T,\qquad
 \Lambda=2a\beta_{\rm bare}(1+\log\beta_{\rm bare})^2 .
$$
Here $b_\lambda$ is the original smooth summed filter of [separation §2](../../overlap_adjoint_20261205/overlap_spectrum_separation_dec25.md), with support below $\Lambda$. The remainder $H'$ can include transition terms at $c\le u$, since $b_\lambda$ need not equal one there. On separated supports $T=A+H'+O_P(a^P)$ pointwise for each $P$ by [AP limits §3](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md). The original row norms cost fixed powers by [physical rows §§2–4](../physical_rows.md). No nonsmooth partition is used for the high estimate. Define
$$
  \mathcal D_{\zeta}=\{\|A+H'\|<\zeta\|A\|\},\qquad 0<\zeta<1.
$$
Uniformly over the low weights and all $b>0$,
$$
 \boxed{\quad
 \mathbb E_0[\|A\|\,;\ \|A\|\ge b,\ \mathcal D_\zeta^c]
                \le C\,R_N^k/(\zeta^2 b).
 \quad}                                                      \tag{2}
$$
Indeed on this event $b\|A\|\le \zeta^{-2}\|A+H'\|^2$. The estimate also holds on replacing $\|A\|$ on the left, including in the event, by the supremum over choices satisfying the noncancellation condition. For this variant take $\sup\{\|A\|:\|A+H'\|\ge\zeta\|A\|\}$ with empty value zero. At a cutoff the disk of weights is finite-dimensional. Equivalently, one can always scale down a candidate to the allowed radius because $A+H'$ is independent of $w$.

For example, take $\eta=.001$, $\zeta=a^{.01}$. For a pair of physical currents the part with norm $\ge a^{-.13}$ *outside* $\mathcal D_\zeta$ contributes $O(a^{.008})$ in first absolute moment. For one current the threshold $a^{-.08}$ gives $O(a^{.009})$. For two auxiliary ends **all** low windows on $\mathcal D^c_\zeta$ are uniformly square integrable in the sense of a bounded second moment at each fixed $\zeta$. At any $\zeta$ their first-moment tails satisfy (2). These bounds allow a bounded spectator even on all microscopic data. No large moment of a divided pair is assumed.

On the remaining event with $A\ne0$ one necessarily has
$$
 |\,\|H'\|/\|A\|-1\,|<\zeta,\qquad
 \frac{\Re\,{\rm Tr}(A^\dagger H')}{\|A\|\|H'\|}
      < -1+\frac{\zeta^2}{2(1-\zeta)} .                         \tag{3}
$$
Use the reverse triangle inequality and expand the squared norm of the sum. Thus for fixed $\delta>0$ the earlier two-current estimate of order $\delta a^{-2-2\theta}$ up to polylogarithms can be almost saturated in a first moment only by near-perfect compensation in the very same row matrix at the very same field. The bound controls large readings on the complementary configurations, without assuming a spectral gap or an orientation for the inverse transport. The small norm region below the thresholds in (2) remains relevant for a finite limit.

## 2. The two complete lines and their reentry

Use [square (1)](../../overlap_adjoint_20261205/overlap_division_square_dec24.md) on two complete lines $(f,\bar f J_{\rm spin})$ and $(g,\bar g J_{\rm spin})$ with their two chirality signs, in that order. Write $P(f,g)$ for this *centered* four-slot coefficient. For opposite signs,
$$
 \begin{aligned}
 P(f,g)&\ge0\quad\hbox{on all ranks},\\
 P(f,g)&=p_0\left(|fKC^{-1}g^T|^2+
                     |fKC^{-1}(\bar gJ_{\rm spin})^T|^2\right)
                                                \quad (p_0>0).    \tag{4}
 \end{aligned}
$$
The minus sign on the determinant of the two-by-two block cancels the sign on the minus line by [rows (1)](../../overlap_adjoint_20261205/overlap_spectrum_rows_dec25.md). This works with dependent or gauge-dependent rows. A two-slot coefficient vanishes on the kernel by the mod-four rule. In (4) the $(2,2)$ stratum can survive, and for two same-sign lines below retain $(4,0)$ or $(0,4)$ as well. On each singular field use the entire kernel top with the signed determinant on every assignment and the complementary ket, as in [saturation (1)](../../overlap_adjoint_20261205/overlap_mixed_saturation_dec25.md). No restriction on the vacuum denominator is made.

There are three possible groups of two letters in the proof.

* A current group consists of two physical currents of the same chirality with smooth profiles on the same side. They may have independent reference orientations. In this paragraph take the reference bounds to be one.
* A probe group at sign $\sigma$ is a sum over microscopic sites of the signed centered complete color line of that sign, summed over its three colors, with nonnegative smooth profile and multiplier
$$
               r_N=a^4 L^{(3-\theta)N}/h^2                       \tag{5}
$$
in the original $h$-units of [insertions §2](../../overlap_adjoint_20261205/overlap_division_insertions_dec24.md). This is a test of the same charged block. Indeed $\|(C_{N,0}^{(3)})^{-1}\|\le L^{-(3-\theta)N}$ by the normalized direct step bound $2\le L^\theta$ of [inverse §1](../../overlap_adjoint_20261205/overlap_division_inverse_dec24.md). Thus its reference vector $L^{(3-\theta)N}(C_{N,0}^{(3)})^{-1}e_\sigma$ has norm at most one, up to fixed choices of coordinates and line signs. This deliberately conservative **test coefficient** is not a mass fit. No logarithmic mass theorem from a thermal ensemble is used.
* A retained group is an actual centered output spin line at $s$. Sum over colors when desired. The bra transfer on a single incoming ket uses the same forest before multiplying substituted slots, as in the algebraic prescription of [window target](../../overlap_adjoint_20261205/overlap_window_target_dec25.md). Apply the AP density input to the two output slots of [probe (2)](../../overlap_adjoint_20261205/overlap_spectrum_probe_dec25.md), preserving their shared history. For two retained groups use its four-slot coefficient.

For at most two such groups, with distinct microscopic groups on separated sides, [AP hierarchy §1 items 1–3](../../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) and [density §1](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md) give $O_{s,d,\Delta}(1)$ in the **renormalized** experiment at birth $N$. At fixed degree take the stated coefficient, with the finite change to the prescribed order of the odd sources. The constant depends on profile bounds and the compact box. Each charge-two group alone has no scalar. This follows by the quarter turn since two equal-sign letters have charge $2\bmod 4$, and the charged two-slot coordinate has that charge too. No mixed scalar subtraction contributes since it is supported on a common coincidence by [scalar (3)](../../overlap_adjoint_20261205/overlap_division_scalar_dec24.md). There is no subtraction between a retained slot and a mark in the centered experiment. Initial quadratic changes between separate sides vanish since the profiles are tested at one site. The sole possible initial change within a group is the ordered degree-two counterterm in the two odd labels, in the charged two-dimensional block. Keep both of its orientations, since the charge restriction is only modulo four.

Here is its size. Use [connected (2)–(3)](../../overlap_adjoint_20261205/overlap_division_connected_dec24.md) and [collision (2)–(9)](../../overlap_adjoint_20261205/overlap_division_collision_dec24.md), with its radii stripped at each homogeneous degree. For two odd labels of unit size the linear directions at level $j$ cost $C L^{-(1/2-\theta)j}$ per anchor by (3) there. In (4) there the linear map on the subtracted even part costs $C L^{1-9/10}$, with the same step constants for which the weighted contraction in (5) there holds. The forcing costs $C_\eta L^{-(1-2\theta-\eta)j}$ by connected (3) and collision (2). In explicit terms, multiplying back the two radius factors of $L^{(2/5)j}$ in that recursion, the weighted forcing decays as $L^{-(.18-\eta)j}$, and the next-step multiplier on the weighted $Q$ is $C L^{-.3}$ with $C L^{-.3-.08}\le1/2$. Starting at $Q_N=0$ the resulting geometric sum therefore yields, in **unweighted** units,
$$
   \|Q_j\|+\|z_j\|\le C_\eta L^{-(1-2\theta-\eta)j}.
$$
The lift (7) there multiplies by at most $L^{-(1-\theta)(N-j)}$. Since $1-\theta>1-2\theta-\eta$,
$$
  \|v_N^o\|\le C_\eta L^{-(1-2\theta-\eta)N}
             \le C_\eta h^2 r_N\,L^{(3\theta+\eta)N}.              \tag{6}
$$
This bound holds at every microscopic root. The corresponding initial pair uses $v_N^o/h^2$ times the product of the profiles there, with its original sign. It need not be constant over the roots.

Write $D_N'=L^{(3\theta+\eta)N}$. To undo the changes use the following order, always **before** estimating an absolute square by (4).

1. Two probe groups, a probe and retained group, or two retained groups have no changes. Their complete-line masses are nonnegative and integrate to at most a constant on these tests. For a varying complex coefficient on a microscopic probe, bounded in absolute value by its multiplier times a fixed nonnegative smooth majorant, domination holds site by site for the positive integrals. The majorants can be one on the relevant compact supports and have disjoint slightly enlarged supports. This uses both signs separately.
2. A current group with actual partner and one probe or retained group has one change. For unit reference bounds on **both** odd slots, subtract the change. Its integral is bounded in absolute value by $C D_N'$ by (6) and step 1. The remaining raw complete-line mass is positive. This also bounds it with arbitrary dominated weights on the other probe. When the two odd slots have different reference bounds, multiply the estimates by their product by multilinearity. For a partnered group, divide both slots by positive real constants, retaining the positivity of the resulting multiple.
3. Two partnered current groups have two changes. Subtract each product of one change and the other raw group, then the product of both changes, from the renormalized answer, keeping the signs from the original exponent. Both changes are even. The two one-change terms are bounded by $C(D_N')^2$ by step 2, and the simultaneous change by step 1 with the same cost. In terms of *renormalized* mixed experiments the simultaneous term would instead be added back once. This last identity is inclusion-exclusion at fixed positions and orientations. The estimates themselves use positive domination on the raw terms, so no analyticity of the changing site coefficients is needed.

For a unit physical current the partner need not be presumed to have the same unit reference. In clover coordinates conjugation and multiplication by $J_{\rm spin}$ give a fixed isometry up to fixed basis costs, since the colored clover components are real. Pull back by the same ordered inverse in [inverse (6)](../../overlap_adjoint_20261205/overlap_division_inverse_dec24.md). Its scalar factor cancels in the condition number. Both the normalized step and its inverse cost at most $L^\theta$ on the odd block, giving partner cost $C L^{2\theta N}$. This procedure includes the full gamma combination and uses the conjugate profile. Combining the costs gives $D_N'L^{2\theta N}=R_N$ per current group. Apply (4) entrywise on fixed-size stacks. This proves (1), and the bounds before division hold with all forced strata. In particular one has not inferred anything about a low subtotal from an equality of four-row scalar tags.

## 3. What part of the inverse row still costs powers

Let $\psi$ be a smooth nonnegative scalar cutoff equal to one outside a fixed open neighborhood of the support of a current $F$, zero on a smaller such neighborhood, and $\le1$. Take a probe on the opposite chirality with this profile in step 2. At fixed $d$ use a finite partition if needed. The full color sum in (4) gives
$$
 \boxed{\quad
   r_N \mathbb E_0\|F K\sqrt\psi\|^2\le C R_N,\qquad
   r_N \mathbb E_0\|B_s K\|^2\le C .
 \quad}                                                       \tag{7}
$$
The second bound uses profile one and the retained group. For the first the other slot is constrained only in **position**, with no smoothness imposed on the inverse. These estimates apply to *all* configurations in the integrated sense, including the correct positive completion at rank loss. Compare the global bound
$$
 \mathbb E_0\|F K\|^2\le C_d Q(y) a^{-3-2\theta}                   \tag{8}
$$
from [local (4)](../../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md) and [bottom (2)](../../overlap_adjoint_20261205/overlap_spectrum_bottom_dec25.md), with a fixed polynomial $Q$. To specify its AP application, only the original clovers are needed. For the unscaled $a^2 F_p/g$ column the first step uses the raw bound of [linear §1](../../overlap_adjoint_20261205/overlap_division_linear_dec24.md) with the flag payment from insertions §2, and connected (3) on the two odd labels and one unit site-sum bilinear. The single cell coefficient costs $a^2$ times a polynomial in $y$ per odd label. The position tests may be taken constant with the lifted smooth profile included in the bound, or restricted as in tests §1. On further steps the odd and even multipliers are $CL^{1/2}$ and $CL$ with the child counts. The lower subsets cannot give a scalar by charge or parity. Equivalently use the local §2 induction, with multipliers $L^{3/5},L^{6/5}$ including the same fixed slack. Its scalar sum has ratio $L^{-4+12/5}$ after the root count. Those inputs and their first-box and vacuum constants are precisely AP hierarchy items 2–3. Multiplication by the physical orientation and $a^{-3/2}$ gives (8). No fitted thermal mass slope is transferred.

For clarity one can use (7) in an actual low contraction without treating a position cutoff as a spectral projector. Take $X=F K$, $Y=G K$ and $C^{-1}$ on the transposed right leg. On heights $0<c\le u<1/2$ define $M=w(|D|)K^{-1}$ there and set it to zero elsewhere. Its norm is at most $u/\sqrt{1-u^2}$. Since $K C^{-1}=C^{-1}K^T$,
$$
                   A=X M C^{-1} Y^T .                              \tag{9}
$$
For a current write $X=X_{\rm n}+X_{\rm f}=X(1-\psi)+X\psi$, and similarly at the other end. Count an entire auxiliary row as far. In any term of (9) at $u=a\delta$, one can bound the sum of trace norms over **all distinct low heights** by multiplying $C\delta$ and the two appropriate entries of
$$
 \begin{array}{c|ccc}
 \text{end}& B & J_{\rm f} & J_{\rm n}\\ \hline
 \sqrt a\,(\mathbb E_0\|\cdot\|^2)^{1/2}
       \text{ upper bound} & C a^{-\theta/2}
       & C a^{-\theta/2}R_N^{1/2}
       & C_d Q'(y)a^{-1-\theta}.
 \end{array}                                                       \tag{10}
$$
Here the dots stand for the corresponding pieces of $X,Y$. Apply Cauchy–Schwarz across spectral spaces **after** each position restriction and then under the vacuum law. In particular the exponent loss of a current-current term with two far ends is $.061$ at $\eta=.001$, compared with $2.02$ in the original bound, and that with only one far end is $1.0405$ up to $Q'$. This gain applies with a fixed physical separation from the probe, without a favorable assumption on the spectral eigenfunctions. The near-near term still loses $2.02$. Equation (10) for $B$ uses the conservative normalization (5) and does not improve any independently available charged logarithm. The uniform result for two $B$ ends here is (1)–(2) on the indicated part of the window problem.

## 4. A case in which the low subtotal is detected

Suppose the low window contains a single distinct height $c<1/2$, the remaining heights are at least $v>c$, and $w$ keeps the entire low block. Define the dimensionless physical visibility
$$
 \alpha=\frac{c\|A\|}{\sqrt{1-c^2}\,\|F\|\|G\|} \in [0,1]
$$
for nonzero stacks. With $T$ as in (1),
$$
       \|T-A\|\le \|F\|\|G\|/v,\qquad
       2c\le v\sqrt{1-c^2}\,\alpha\quad\Longrightarrow\quad
                       \|A\|\le2\|T\| .                            \tag{11}
$$
This is an operator-norm bound on the inverse on the complement. Thus (2) holds on this event with $\zeta=1/2$ and **no** high-filter error, using $T$ itself, also for variable $v$ and $c$. There is no presumed lower bound on $\alpha$. The [periodic example](standing_wave.md) gives open sets where $\alpha$ and the actual overlap scales can be estimated and (11) applies, as well as a quantitative counterexample to a deterministic shortcut.

The useful restriction for a further argument is the following. For a matrix reading on the complement of a bad event, a bound on
$$
  2\,\mathcal Z^{-1}\int_{p_0>0}
      p_0\big(-\Re\,\mathrm{Tr}(A^\dagger H')\big)_+\,d\mu          \tag{12}
$$
controls the *extra* squared cost of either part beyond (1), by expanding $\|A+H'\|^2$. In particular for $B,B$ an $O(1)$ bound in (12) proves a uniform second moment on the whole window. With an exact jump mask $w$ one can instead take $H'=T-A$. Then (12) involves only distinct-height matches, because the two masks are disjoint. On each invertible draw the product with $p_0$ between **distinct** heights has an undivided expression. In the centered ordered four slots $f,\bar f J_{\rm spin},g,\bar g J_{\rm spin}$, put the low projection on the first and third slots and the complementary projection on the second and fourth. Mixed pairings across these orthogonal projections vanish, and the only match is $(1,3)(2,4)$, with Pfaffian sign minus canceled by the two line signs. The value on this stratum is $p_0 A_{fg}\overline{(T-A)_{fg}}$, by the quaternionic identity of (4). Take the real part and sum the entries. In using this coefficient in (12), impose the stated invertible restriction or track the singular top independently. This is a **signed** disjoint four-slot reading. Its absolute integral is not estimated by the unsigned unfiltered square. The same observation for smooth masks requires keeping the overlap of the masks. Formula (12) is a remaining sufficient test for boundedness, without a sixth moment. A bound alone would still leave identification of a shrinking-window limit and its pairing with the complementary filters to prove.

Throughout, the two-row identity contact is zero for opposite chiralities. Centering the auxiliary output uses the common exponential, whose cross entry vanishes here. The clover current has no birth. In the full polynomial retain all ordinary contacts, the original equation–ordinary cross and the full equation self subtraction by [insertions (2)](../../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) and [AP raw §1](../../overlap_adjoint_20261205/overlap_ap_raw_dec25.md). They are never filtered. The actual two-slot field value carries the opposite sign to the source coefficient. No fourth-power expectation of a divided inverse, new trajectory, or transfer of another mass law enters the proof. Positive powers such as $.008$ in the suppressed pieces can be reduced and the constants absorbed by period-dependent onsets. The remaining constants are not claimed uniform on expanding boxes.
