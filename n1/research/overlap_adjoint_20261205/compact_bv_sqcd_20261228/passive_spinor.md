# A single passive spinor in a microscopic Ward row

At the latest upstream input a raw output fermion hitting a Ward row has a $C_\epsilon M^\epsilon$ estimate. We improve this to $C_\epsilon M^{-1+\epsilon}$ on the entire **current charge**. For the other charge we reduce all such responses to **one scalar coefficient per row** times a common curvature insertion, with the same power error. The scalar is measured by an explicit projection of the original integration. In units of a bare comparison insertion it tends to zero. This last fact, by itself, does not give absolute smallness in the physical units.

This is an author-side conditional extension of the measured $SU(2)$ calculation at [4f1d27a7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4f1d27a7d3976f57f302915fe5a06e3c4f1ae959). Keep the hypotheses on the November and overlap estimates, massless fit, four AP spin axes, orientation, support, trivial center, common schedule with its selections, and order of limits of the following inputs.

* [Single (1)–(5)](../overlap_raw_passive_dec28.md), [Joint (1)–(3)](../overlap_raw_joint_dec28.md), and [Graph sections 2–6](../overlap_local_pair_graph_dec28.md) give the actual raw incidence and the measured comparison. We keep their positive margins **between physical roots** and allow the same auxiliary coincidences.
* [Auxiliary (1)–(5)](../overlap_microscopic_marks_transport_dec26.md), [Bands sections 1–2](../overlap_schedule_bands_dec26.md), [Columns (2)](../overlap_schedule_columns_dec26.md), [Step sections 1–3](../overlap_schedule_step_dec26.md) and [Supercurrent sections 2–4](../overlap_supercurrent_separated_dec25.md) specify the single-label comparison. Use the original signed averages of placements.
* Use the two equations and six parts in [Rows (1)–(3)](../overlap_complete_breaking_dec26.md), with [Breaking Lemma 1 and (3)–(6)](../overlap_schedule_breaking_dec26.md), [Startup sections 1–4](../overlap_breaking_multiple_start_dec28.md), [Release (2)–(3)](../overlap_reconstruction_release_dec27.md), and [Count section 1](../overlap_cubic_count_dec28.md). Use unmasked full rows here. At the fine cutoff use $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$, $H_s=M/m_s$, $y=x_N$. Write $h_s$ and $t_s$ for the ordinary letter and link units. The physical factor on a site row is $Z_N=k_1/(a_N\Lambda_N)$.

## 1. Two kinds of spinor

Fix plus output. Denote the charge $-1$ component of a row by $U^-$ and the charge $+1$ component by $U^+$. Charge means the centered grading modulo four. Use the reflected convention for minus output. The current has the first of these charges. Before identifying any exterior copies make the substitution of Single (1) at **exactly one slot**, summing positions with their original signs. Call this operation $R$. Thus a chosen letter becomes $\omega=C^{-1}\zeta'$ at the fine level, with
$$
                 \omega_{\rm fine}=S^T\omega_{\rm coarse}           \tag{1}
$$
at each step in field order. Here $S$ is the spin-scalar column of Auxiliary, with its wave, real adjoint matrices and AP signs. Ordinary letters still have their original centered transfer. No Gaussian contraction is ever made with $\omega$. In particular the sign of the removed middle letter in a cubic is essential.

For grading the separate copy give $\omega_\pm$ the charge $\pm1$ and the spin transformation of $X_\pm$. This is legitimate before identification, since the substitution into each homogeneous word preserves its formal charge and spin, and (1) commutes with those two actions. It is not a claim of a chiral symmetry for the raw output after its half form is restored. Consider one such label with even ordinary parity and exactly one $\omega$, at a root. The ordinary list can be empty. For a constant profile test define the reading $P$ by taking

1. the regular coefficient with **no ordinary slot** on the common lift,
2. a constant external spinor test, with each color transported to the root,
3. its first derivative at identity on the normalized potential of a constant curvature.

Use the usual field readings on regular patches and the same summation over regular entries as in Columns. Exceptional entries are retained in the norm and in the transfer. No reading is assigned to a frozen frame. Normalize $P$ by the map $F,\omega\mapsto\gamma(F)\cdot\omega_+$ on plus output. Here and below take the clover of the active convention, normalized to have unit differential on this constant curvature. Equivalently use the compact representative
$$
                    A^{\rm bare}_s=t_s^{-1}
                          [\,\gamma(F)\cdot\omega\,]_+              \tag{2}
$$
with its raw interpretation at the physical start and its regular compact representative at an intermediate start. This has reading one in link units $t_s$, with no $h_s$ on the external variable. If using a curvature carrying a fixed numerical stencil factor divide by its linear reading throughout.

**Only one possible reading.** On the full charge-minus channel $P=0$. Indeed a term with no ordinary slot would have to use $\omega_-$ by charge. The central inversion in the proper spin group acts on a chiral spinor by a common sign times its chirality. A curvature is even. A constant profile has no changing derivative. Thus the map into plus output vanishes. This conclusion is about the full tensor **summed over positions** on this test.

For charge plus only $\omega_+$ is eligible. Invariant color pairing is unique since the adjoint is irreducible. On the spin factor consider the coefficient of the $12$ curvature. Flipping axes 1 and 2 fixes this plane and forces its matrix in $\operatorname{End}(S_+)$ to commute with the restriction of $\gamma_1\gamma_2$. Its commutant is spanned by that matrix and the identity, by its two distinct eigenvalues. Flipping axes 1 and 3 changes the sign of the curvature and eliminates the identity. Proper signed permutations carry the $12$ plane to every other plane, fixing all relative factors. Thus (2) spans precisely the possible reading. In a cubic this argument applies after transfer as well as before, since unmarked contraction preserves charge modulo four by Supercurrent section 3. A slot with chirality different from the total charge cannot reach a zero-ordinary-slot term on its own.

## 2. The one-step estimate

Use an input array $G$ with the symmetries just described, linear in $f$ with [Breaking (3)](../overlap_schedule_breaking_dec26.md) as profile norm. Use the norms and reserves of Single section 2 and Auxiliary section 3 on the regular and exceptional increments, including the second moment on the maximum slot distance. For the transfer from $r$ to $r-1$ let $\mathcal T_r$ include **all** $L^4$ children of one chosen parent, $L=L_r$, $j=J_r$. Then
$$
 \begin{aligned}
          \|\mathcal T_r G\|&\le C_j L^{-1/2}\|G\|,\\
          \|\mathcal T_r G\|&\le C_j L^{-3/2}\|G\|
                                                    &&\text{if }PG=0,\\
   |P\mathcal T_r G-L^{-1/2}(t_{r-1}/t_r)PG|
                              &\le C_j L^{-3/2}\|G\| .             \tag{3}
 \end{aligned}
$$
As usual the constants on the right are fixed before choosing the ratio. Costs with constants fixed after the ratio need the delayed weak, contraction or tail gains of Step. Choose the prescribed orders with the fixed finite reserves for this argument. Equivariance of the arrays includes the signed placement averages and the lifts at the spin seams. The first inequality is Auxiliary (2). Here are details for the extra power in the other two.

**Displacement of the external test.** On a regular short lift write the flat part of (1) as
$$
      K(u,v)=L^{3/2} p_L(v-Lu),\qquad
                   p_L=b_L^{*(j-1)}
$$
with $b_L$ the uniform centered box on $L^4$ sites. In this paragraph only, $b_L$ denotes this probability kernel. Omit the scalar wave in the comparison. There is an exact constant-test factor $\sum_u K(u,v)=L^{-5/2}$ by residue uniformity. For a unit change of $v$ along an axis, difference just one box. Its absolute sum is $2/L$. The remaining boxes still have residue mass $L^{-4}$. Hence
$$
                  \sum_u|K(u,v+e)-K(u,v)|\le 2L^{-7/2}.           \tag{4}
$$
Relative to a root $o$ at distance $d_v$ from $v$, the output displacement from its parent is at most $C_j(1+d_v/L)$. Using (4) for $d_v\le L$ and the undifferenced bound otherwise gives
$$
   \sum_u (1+d(u,\pi o))^2|K(u,v)-K(u,o)|
                    \le C_j L^{-7/2}(1+d_v)^2 .                    \tag{5}
$$
Thus no third moment of the original external position is needed. Use the common lift **before** applying (4). On a seam use the same spin frame for both the test and the coefficient. Curved transports, their derivatives, changes of lift on guards and the wave error are estimated before this replacement by Auxiliary section 3.

**Only one type left.** Work before the child sum. Unmarked nonlinear corrections with one distinguished label, changes of the wave, nonempty ordinary contractions, long and exceptional inputs use the one-step estimates of Auxiliary section 3. In those estimates retain $L^{-11/2}$ here. More explicitly, the delayed short errors have $L^{-j-2}$ with $j\ge6$, contractions have the two end gains and $b_L/h_r^2\le L^{-j-3}$ in the contraction notation of Step (1), and a long input with cover size $n\ge\lceil L^{1/3}\rceil$ pays any fixed additional power, using $L^6\le n^{18}$ against the spare exponential. All derivatives on a true transport have the weak gain on the regular short part. This includes the additional root transport for the reading. Hard decisions use their actual inspected sets. The startup at $N$ uses the grouped density for the derivative of the collar, as in Single section 2. If two or more ordinary slots remain open, the required bound already follows from $L^{-5/2}L^{-3}$ in Auxiliary (5), with its summation of additional slots. Only a **single external slot without ordinary slots or contractions** needs further consideration.

**Curvature cancellation.** Transport the input tensor of that slot to the root separately at each of its positions, compensating in the outgoing path. The tensor at identity is zero by color. Its value and differentiated value through the required order on the stationary argument have the $C_jL^{-2}$ bound of Auxiliary section 3. Thus (5) pays $L^{-11/2}$ for replacing the external end by the one based at $o$. In the remaining term this end is the same for all slot positions. Expand the deterministic one-form on the old support through degree one with the quadratic remainder, of costs $C_j/L,C_j/L^2,C_j/L^3$ in the direction norm by Columns section 2. A constant or curl-free linear argument is a lattice gradient there. The first differential on such a gradient vanishes. When another variation occurs, use the differentiated gauge identity of Columns section 2, with the gauge parameter zero at the root. A derivative of the gauge vector field retains a factor $t_r$ in normalized logarithms. This controls in particular two constant arguments in the second differential. Explicitly, for the transported tensor $T$ and gradient $d\varphi$ one has on this lift
$$
      D^2T(0)[d\varphi,H]=-DT(0)[(D V_\varphi)(0)H],
$$
where $V_\varphi$ is the gauge vector of parameter $t_r\varphi$ in link logarithms divided by $t_r$. Its derivative is bounded by $C_j'(1+b_r)^{C_j'} t_r$ on the indicated polynomial directions. This error uses delay. Two positive-degree deterministic arguments already give $C_j L^{-4}$ and three arguments give at least $C_j L^{-3}$. Taylor expansion through the second differential and its integral remainder therefore leaves only the constant curl in the first differential at order two. For output derivatives use the same expansion up to total order three, or bound at the actual argument if there are already three or more first variations. Higher variations of the stationary map cost the delayed error of Columns. This requires no extra derivative at the top order. For a nonconstant profile replace its restriction at a child by the value at that child's root. The error in the input profile norm relative to the output norm is $O(L^{-1})$ on the child descendants by Taylor and the derivative scaling. As in Breaking (3)–(5), for a general array one uses a smooth cutoff in child units equal to one on this descendant set, since the profile is read there. This error uses the first bound in (3).

The constant curl now pairs with the complete constant-slot reading and vanishes if $PG=0$. This proves the second bound. For a constant coarse test of (2), the flat curl reading has coefficient $L^{-2}t_{r-1}/t_r$ by Columns (2) or Supercurrent section 2. Changes of origin contribute gradients only. The external test gives exactly $L^{-5/2}$ by (4) and the preceding residue identity. Multiplying by $L^4$ gives the third bound by subtracting the representative (2) from an arbitrary array. There is no inverse wave or ordinary letter normalization in the displayed leading factor.

## 3. A scalar fit with a relative error

We keep the finite fitted coefficient separate from a continuum normalization. In this section divide out $Z_N/h_N$ from the single raw response to the physical site row, in **both** channels. Call the resulting input $G_N$, so $A^{\rm bare}_N$ of (2) is in the same comparison units. In the leading charge-plus cases it is important that this convention does not put a charge-one letter weight on the passive variable. We have
$$
        \|G_N\|\le C_{J_N},\qquad
   |PG_N|\le C_{J_N} g_N^2,\quad g_N^2=4/\beta_N,                   \tag{6}
$$
with the startup convention of raw costs, at late cutoffs. For the power comparison only, a subpower in $M$ in the first bound is sufficient.

Here are the details. On the regular set all remaining linear site pieces with a curvature or a force have the common link divisor $t_N$. The derivatives and values of these normalized coefficients are those of Breaking Lemma 1 without the input and output ordinary letter weight. The same estimates apply with (1) at an actual displaced end. The bare costs before the first push include the true tail tests on kernel chains. A cubic leaves at most two ordinary slots and the factor $g_N^2 h_N^2/t_N$, and a one-letter internal contact leaves $g_N^2/t_N$. All finite weights fixed after the ratio on these latter terms are absorbed by the weak factor $x_N^{-1/2}$ and the delays of Step. The bare collar derivative on an exceptional face is only used together with the density and the gain there. This gives the first estimate, including the first-step interpretation in (3). On constant tests only a charge-plus single linear term can contribute to $P$. By Rows (3) it suffices to check the two equations. In the first, differentiating the curvature leaves the flat $D(0)$ on a constant spinor, which vanishes. Differentiating the kernel leaves the zero curvature. The force in the second has charge minus. Its one-letter internal contractions, including both terms of Supercurrent (9a), have $g_N^2$ and the differential on a normalized one-form restores the lost $t_N$. Use the absolutely summable differentiated block chains of Breaking Lemma 1, including for the closed trace. The bare three-slot part has two ordinary slots left, so it has zero reading. For exponential tails whose lifts can leave the regular patch use the same long-input convention as Columns. On an infinite-lift reading truncate the kernel and then take the limit by exponential summability. On a local reading, the omitted tail is at most $C_j e^{-c b_N}$ (or $C'_j e^{-c'_j b_N}$ at the assigned short boundary) times fixed polynomial costs, below $g_N^2$ by delay. These choices give (6). Charge minus has zero reading at every stage.

Here is the fit for charge plus. At and below $N$ build one column
$$
      A_N=A^{\rm bare}_N,\qquad
      \mu_r=P\mathcal T_r A_r,\qquad
      A_{r-1}=\mu_r^{-1}\mathcal T_r A_r
                                                        \tag{7}
$$
down to a fixed sufficiently late level $s_0$, independent of $N$. Thus $PA_r=1$. Choose levels with the needed patch, lift and order requirements. On them
$$
    \|A_r\|\le C_{J_r},\qquad
       L_r^{1/2}\mu_r=t_{r-1}/t_r+O(C_{J_r}/L_r).
$$
Indeed split off the compact representative at each step, bound its full output by (3), and its difference from $A_r$ by the second line of (3). The latter gains $C_j/L$ after normalization. This closes the uniform estimate exactly as for one column in Breaking Lemma 2, since all the finitely neighboring pre-ratio constants are fixed before $L$. In particular after increasing the fixed onset if necessary, $1/2\le |L_r^{1/2}\mu_r|\le 3$ by $1\le t_{r-1}/t_r\le2$. No positive-metric inverse of a vacuum amplitude has been taken.

For $s\le u$ put $\mu_{s,u}=\mu_{s+1}\cdots\mu_u$, $H_{s,u}=m_u/m_s$, and let $G_s$ be the full transport from $N$ with the profile still attached. Our scalar is
$$
                  \theta_N(U^+)=\frac{P G_{s_0}}{\mu_{s_0,N}},
                     \qquad \theta_N(U^-)=0.                     \tag{8}
$$
The readings use constant profiles. By translation of the rooted arrays this is a single number, independent of the physical profile and of the later tested observations. For $s_0\le s\le N$ and any $\epsilon>0$ we get
$$
 \begin{aligned}
    \|G_s-\theta_N\mu_{s,N}A_s\|
                       &\le C_\epsilon H_s^{-3/2+\epsilon},\\
    |\theta_N-PG_N|&\le C_\epsilon L_N^{-1+\epsilon} .
 \end{aligned}                                                       \tag{9}
$$
In the first line allow the pre-ratio factor $C_{J_N}$ on the right, in particular at $s=N$. The first line in the minus channel means $\|G_s\|$ alone, with the same convention. Consequently $\theta_N=o(1)$ on the increasing schedule. A different selected fixed $s_0$ changes it by at most $C_\epsilon M^{-1+\epsilon}$. In (8) the reference is the actual propagated column including $S$, not a column with only its flat part.

To check the bounds, write $G_r=p_r A_r+R_r$, $p_r=PG_r$, $PR_r=0$. Then
$$
     p_{r-1}=\mu_r p_r+e_r,\qquad
     e_r=P\mathcal T_rR_r,\qquad
     |e_r|+\|R_{r-1}\|\le C_{J_r} L_r^{-3/2}\|R_r\| .
$$
Each interval product of the pre-ratio constants, including any fixed powers here, is bounded by $C_\eta H_{s,u}^\eta$ for any $\eta>0$ by Count section 1. The same applies to the factors in $|\mu_{s,u}|^{\pm1}$ after removing $H_{s,u}^{\mp1/2}$. It follows first that $\|R_r\|\le C_\eta C_{J_N} H_r^{-3/2+\eta}$ and $|e_r|\le C_\eta C_{J_N} H_{r-1}^{-3/2+\eta}$. Also
$$
       \theta_N=p_N+\sum_{r=s_0+1}^N\frac{e_r}{\mu_{r-1,N}},
        \qquad
       p_s-\theta_N\mu_{s,N}
            =-\mu_{s,N}\sum_{r=s_0+1}^s\frac{e_r}{\mu_{r-1,N}} .
$$
The summands in the first sum cost at most $C_\eta C_{J_N} H_{r-1}^{-1+2\eta}$. Sum geometrically starting at $H_{N-1}=L_N$, absorbing $C_{J_N}$ into a further arbitrarily small power of $L_N$. In the second sum start at $H_{s-1}\ge H_s$, then use $|\mu_{s,N}|\le C_\eta H_s^{-1/2+\eta}$. This gives (9) and the independence to the stated precision. For the minus channel apply the second bound of (3) directly at every step. This proves the gain even for a single occurrence with no other raw output present.

## 4. The full measured comparison

Here is the statement in the notation of [Joint (2)](../overlap_raw_joint_dec28.md#1-the-retained-contact). Use the same $Y^{\rm raw},Y$, with centered and raw output species and the remaining contact operations there. Let $Y_A(S)$ be $Y$ with the indicated mandatory Ward occurrences replaced by
$$
                  (Z_N/h_N)\, A^{\rm bare}_N(f)                     \tag{10}
$$
in the separate primed copy, with the same eventual identification and signs as in Single. At minus output use the mirror column. The profile and original label stay on (10), and there are no elementary direct shifts on this replacement. Put $Y_A(\varnothing)=Y$. Write $\mathscr S=e^{-P-B-T-\mathsf R_N^{\rm loc}}\mathcal C$ **only in this paragraph and below**, with $P$ in that expression the numerical subtraction of Joint, distinct from our reading. For a fixed extraction $I$,
$$
 \boxed{\displaystyle
   \left\|\left[\mathscr S\left(
       Y^{\rm raw}-
         \sum_{S}\Big(\prod_{i\in S}\theta_N(U_i)\Big)Y_A(S)
                       \right)\right]_I\right\|_{\rm TV}
           \le C_\epsilon M^{-1+\epsilon}.}                       \tag{11}
$$
Here separate the two charges by linearity at each row. The sum can be restricted to the **same chirality as the output spin** in each eligible response. For a list of current-charge Ward rows, including their projected breaking parts, (11) has just $Y$ on the right of the subtraction. Thus the auxiliary raw incidence is already negligible there, without fitting a new number. The same statement holds with only $e^{-P}$ among the numerical exponentials. Physical contacts and the remaining hypotheses of Joint are unchanged.

**Proof.** First (10) itself obeys the full Single estimate for a chosen Ward row. Its input price is $M^{1/2}$ up to a subpower by Release, and (3) and (7) give the ordinary external-only interval bound of Single before any joining. It has the assigned clover support, the same lift convention and no additional active slot. For a chosen row replace the difference $R U-\theta_N(Z_N/h_N)A^{\rm bare}_N$ as one passive letter insertion, including its retained coefficient on each remaining ordinary monomial. Here $U$ includes the physical normalization. The unrestricted estimate of Single applies to this difference by the triangle inequality. At a cut with no joined local label on this increment use (9) instead. Indeed the search in Graph section 3 assigns **every descendant of the designated ancestor**, including in a term where a dummy site for a removed pair is present. The indicator choices are common for that descendant set. The inversion and projection were used only inside the resulting pure transfer before applying those indicators. In particular the release is not an arbitrary mask on the fine sites.

In Single (3) the old $m_s^{1/2}$ on this pure increment is now $m_s^{1/2} H_s^{-1}$ up to arbitrary small powers of $M$. The column still to be paid from level $s$ to the fixed output costs $m_s^{-5/2}$ by Single (4), hence the result is at most
$$
                          M^{-1}m_s^{-1}.
$$
This includes the terminal bound at $s=N$. If any local label joins the increment, the estimate in Single (3) with $n\ge1$ already gives $M^{-n-j'}m_s^{-2-n/2}$ after paying the same column. No further gain from (9) is used there. Those powers remain available: as in Single after (5), the joined local labels here are not used in a charged stopping estimate. The other pure local increments and restricted scalar pairs have their original estimates. At a prescribed frame window one must revert to the window estimate of Single section 3 with its exponentially small deletion error. There is **no** use of $P$, adjoint cancellation or inversion on a frozen frame. The pure unrestricted increments on a success contain none of these marks. The signed comparison on common arguments, the placement and inspection sums of Graph, and the primed-copy restoration thus go through with the saved $M^{-1}$.

Finally apply Joint (2) first, with the actual single hits. Telescope their difference from (10) one chosen occurrence at a time on the retained records. There is one such saved power in every term of this telescoping sum. The path records on all other occurrences only use the unchanged estimates: the $M^{3/2}$ costs of doubles and the short two-cycles are paid by the separated centered groups as in Joint section 4. These groups are disjoint from the chosen physical supports. Neither they nor the fixed assigned columns need the gain on the passive difference. All other coefficients $\theta_N$ are bounded. Restore the bounded numerical factors on the complementary labels as in Joint, without multiplying an error by $e^P$. This gives (11).

## 5. Scope and a finite check

For a same-chirality hit the coefficient multiplying the comparison column in (11) tends to zero **relative** to that column. Its measured size in the original units has so far only the subpower bound of Single. It would be invalid to delete the term by multiplying that bound by an unspecified $o(1)$ or even by a fixed inverse power of $y$. Equation (11) reduces the absolute calibration problem to the product of one scalar and a single reference channel in these units. It does not change the normalization of a physical microscopic breaking, allow collisions of arbitrary physical roots, or prove a master equation for untreated contacts.

[The finite check](check_passive_spinor.py) uses the packet Clifford matrices for the full proper signed rotation group, exercises the chirality obstruction, verifies the displacement and constant-slot factors for actual centered boxes, and tests the triangular subtraction with regenerated readings. The schedule and measured estimates remain conditional on the cited inputs.
