# The mass tangent with varying ratios and arbitrary simple color

For pure super Yang–Mills there is a gauge-invariant local diagnostic of running that does not use a gauge-fixed charged particle propagator. It is the product of two scalar gluino bilinears at short separation. The same calculation determines the coupling derivative needed for the absolute vacuum energy. Here we use **only the parity-even mass tangent**, which works also when the two chiral mass slots have distinct discrete charges.

## 1. Setup and result

Use [Flow](simple_flow.md), [Vacuum](simple_vacuum.md), [Columns](simple_columns.md), [Short distances](simple_short_distance.md) and [Flux](simple_flux.md), with their hypotheses, symbols and input revisions. We give the additional checks for using the following estimates at the revision of Start. This is a conditional result.

| Reference | Input |
|---|---|
| [Tree](../overlap_window_tree_dec25.md), [Loop](../overlap_window_loop_dec25.md) | Open pairs through two link derivatives, Wick transfer and covariance |
| [Pole](../overlap_window_pole_dec25.md), [Gauge](../overlap_window_gauge_dec25.md), [Step](../overlap_window_step_dec25.md) | Mass-minus-wave test, angular contraction and two evaluations of the linear Gaussian law |
| [Match](../overlap_window_match_dec25.md), [Powers](../overlap_charged_powers_dec25.md), [Witness](../overlap_running_witness_dec25.md) | Regular comparisons with masks, exact pair readings and products of factors |
| [Stationary](../overlap_schedule_stationary_dec26.md), [Bands](../overlap_schedule_bands_dec26.md) | Changes of order, exponential rates and endpoint estimates |
| [Trace](../overlap_trace_action_dec26.md) | Linear parity and the real-diameter derivative estimate of section 4 |

Write $R=L_{s+1}$ for a step, $M_{s,t}=a_s/a_t$, and $d=\dim G$. Take
$$
              \mathsf M=\mathsf M_++\mathsf M_-,\qquad
              \mathsf M_\pm=\tfrac12 X^T C P_\pm X .
$$
Use the signed mass coordinates of [Scalar section 1](../overlap_charged_scalar_dec25.md), with $h_s^{-2}$ on the normalized pair and the inverse $h_s^2$ in its reading. Write $v=(1,1)$ and $O(v;f)$ for the renormalized field at reference level zero in the normalization of Short distances (2), that is $O^{[0]}(v;f)=a_0^{-4}O(v;f)$. We choose $J_0$ high enough to include this list from the start. The single-root averaged matrices of Columns satisfy
$$
        \mathsf M_s v
         = R^{-3}(h_s/h_{s+1})^2\lambda_s v .                        \tag{1}
$$
The matrix $\mathsf M_s$ is distinguished by its subscript from the field $\mathsf M$. It acts on the weight-three columns.

**Product.** There are choices of ratios, delays and plateau lengths as in Flow, including the initial stretches of Vacuum, such that, with $u_s=1+\log\log x_s$ in this note,
$$
 \left|\sum_{s\le j<t}\log\lambda_j-\log\frac{\beta_t}{\beta_s}\right|
       \le C\exp(-c u_s^2)
                     \qquad(0\le s\le t\le N).                       \tag{2}
$$
This holds for the actual real couplings and also for the real restarts in section 5. The $\lambda_s$ are positive and have a holomorphic logarithm on their local trial domains. Put
$$
     B=\frac{3\mathcal C}{8\pi^2},\qquad
     \mathcal C=\frac{2l h^\vee}{\ell_L},\qquad
     Z_s=1+\log x_s,\qquad
     \mathcal K_q=\frac{\beta_0}{\beta_q}\prod_{s<q}\lambda_s .
$$
At a limit with the fixed-level data convergent, $\mathcal K_q\to\mathcal K_\infty\in(0,\infty)$.

**Short distance.** Take two nonnegative nonzero compact smooth profiles $f,g$ on disjoint sets at positive distance, set $f_r(x)=f((x-z)/r)$ and likewise for $g$, and put $T=\log(1/r)$. Let $G_N(r)$ be the two-point value for the two **fixed bare representatives** of $O(v;f_r),O(v;g_r)$ at the real displacement in question. The limit $G(r)$ at a fixed physical box with $D_{A,i}>0$, or after the second limit of Positive products on four-space, satisfies
$$
 \begin{split}
     T^2 r^{-2}G(r)&\longrightarrow
       \frac{2d\,a_0^6\beta_0^2}{\pi^4 h_0^4 B^2\mathcal K_\infty^2}
                \iint\frac{f(y)g(y')}{|y-y'|^6}\,dy\,dy'>0 .           \tag{3}
 \end{split}
$$
Here and in (4) take $a_{q+1}<r\le a_q$ with **interior** $q\to\infty$ as in Short distances. We choose the plateaus so these intervals include full logarithmic windows $T_j\le T\le2T_j$ with $T_j\to\infty$. This range is sufficient to calibrate the trace without a constant-ratio comparison trajectory. The formula extends by linearity and continuity to bounded smooth profiles with the same support restrictions, with no positive lower bound for sign-changing tests.

**Derivative at a fixed physical period.** On any common subsequence on which $\beta'_q=\partial_\delta\beta_q$ converges at fixed $q$, put $\beta'_\infty=\lim_{q\to\infty}\beta'_q$ on those limits. Then $\beta'_N\to\beta'_\infty$, with $398/399\le\beta'_\infty\le400/399$. With the insertion coefficients held fixed when differentiating and with $N$ tending to infinity first,
$$
       \limsup_N\left|\frac{\partial_\delta G_N(r)}{G_N(r)}
                          +\frac{2\beta'_\infty}{B T}\right|
                             =o(1/T) .                               \tag{4}
$$
All little-oh estimates here are uniform on the indicated interior intervals for a fixed pair of profiles. The constants of (4) may depend on the fixed box and point. No uniform zero-free complex neighborhood in the volume is used.

## 2. The lifted recurrence

Linear parity $\varpi$ of Trace (5) reflects axis four with $X\mapsto i\Gamma\gamma_4 X$. On each color it preserves $C$ and has determinant one, exchanges $\mathsf M_\pm$, and intertwines the half-overlap quadratic. It is the composition of the two antilinear symmetries in Scalar. Use the paired placements on the ordered tree and its signed images, and the reality convention for the contour pieces of Columns. The two signs at each step are thus exchanged by a **linear** symmetry, including the lifted stencils and any lower subtractions. The proof of this assertion for general color only uses the real adjoint, its invariant metric and equivariance under a constant change of frame. At weight three the axial vector has character zero and inequivalent spin, the two scalars have characters $\pm2$. The scalar block is real with equal diagonals and equal off-diagonals, exactly diagonal for $m=2h^\vee>4$. This proves the invariant line in (1). By Columns (1) and the bound two on successive weight ratios, $|\lambda_s-1|\le1/4$ after imposing ratio bounds, also on the trial disks. Holomorphy follows from the same fixed tests and holomorphic integration as Flow, with the finite column inverse. A useful simplification for this list is that the only reading is the undifferentiated one. The coefficient arrays in this sector have no extracted number, since $\pm2$ is nonzero modulo $m$.

Use unweighted tensors on the covering lattice for the mass **test**, with one factor $1/R$ in the child sum. They represent $h_s^2$ times the normalized pair at level $s$. Indeed
$$
          R^{-1}R^4 h_{s+1}^2\mathsf M_s v
                       =h_s^2\lambda_s v .                           \tag{5}
$$
This equality explains why the $h$ factors in (1) must be taken out before summing logarithms. Tree (1) defines the stationary unweighted pair $F_s^o$ through second gauge order by the actual history. Use the incoming and outgoing filters of Bands (1)–(2). At a constant test all nonprincipal aliases vanish and each of the two open ends transmits $R^{-3/2}$ at every position. The factor in (5) at tree order is therefore exactly one. At first and second order use the stationary graph and the compact-group tree slice of Flow. Its derivatives are evaluated with the actual entry and exit orders. They are the derivatives of the integrated ket divided by the stationary line before applying any vacuum pairing.

Let $W_s$ be the unmarked two- and four-slot response, $V_s^o$ its mass derivative with the mass reading removed. In this paragraph $V_s^o$ is a tangent, not a volume. Start these at zero at $N$. Use $Q_s,Q_s^o$ for the two conditional Gaussian terms of Loop (2), and $D_s,D_s^o$ for the two wave derivatives there, all at flat links. The $Q_s$ in this paragraph is unrelated to a frequency denominator. At step $s$ use $W=W_{s+1}$ and $F,V$ the $1/R$ child sums of $F_{s+1}^u,V_{s+1}^u$. The exact order-two comparison on the cover is
$$
 \begin{aligned}
 W_s&=[\mathcal T W]_{>0}+\beta_{s+1}^{-1}Q_s+\zeta_s D_s,\\
 V_s^o&=[\mathcal T V+\mathcal T(WF)-(\mathcal T W)(\mathcal T F)]_{>0}
            +\beta_{s+1}^{-1}Q_s^o+\zeta_s D_s^o-\alpha_s F_s^o(0).
 \end{aligned}                                                       \tag{6}
$$
Use the finite wave zero of Flow (4) on the first and zero mass reading on the second. $\mathcal T$ is the flat ordered Wick transfer, and the subscript means positive excitation degree. The sign of the mass pair is that of Pole, with unit mass derivative of the inverse near zero. Changing the sign consistently in both input and test leaves $\lambda_s$ unchanged. The tensor product difference in (6) is important even at zero field. It retains contractions joining the pair to the unmarked correction.

We give the rate argument for this additional list. Use the norms of Tree and Loop, with two moments $(1+r)^2$ at the free pair and the responses in addition to the exponential, at a fixed anchor or a distinguished first slot. Take the maximum over the finitely many possible first slots. Use the two band chiralities with all $d$ colors. Signed order and contraction rules are exactly those of Columns. Adjoin the following rows **after** the stationary rows of Stationary section 2, in the order displayed. For the response rows estimate $x_s$ times the row. The same-order coefficients on their inherited parts are bounded as follows.
$$
\begin{array}{c|c}
  \text{row} &\text{coefficient}\\\hline
  F(0)\ \text{minus the projected matching pair}&C_j/R\\
  F\ \text{in one and two based curvatures}&C_j R^{-2},\ C_j R^{-4}\\
  W_4,\ W_2&C_j R^{-2},\ C_j(R^{-1}+R q_{f,s+1})\\
  V_4,\ V_2&C_j R^{-3},\ C_j R^{-1}.
\end{array}                                                          \tag{7}
$$
Here $j=J_{s+1}$, $q_{f,s+1}$ is the test frequency at the incoming level. All $C_j$ in (7) are fixed **before** choosing the ratio.

* For the flat zero readings telescope the two positions through $r\le R$ by one end difference, giving $C_j r/R$. For $r>R$ use the undifferenced ends. The ratio of the moment weights is bounded by $C(1+r/R)^2/(1+r)^2$ as in Loop section 4. Thus one gains $C_j/R$ independently of any lower bound on the exponential rate. In the curvature rows complete the lower derivatives by transports and subtract them before filling the gradient-zero parts with based curls. Each incoming curl costs $C_j R^{-2}$ independently of its color index, by November Theorem 8.1. The two open ends and child sum have net cost $C_j$.
* For $W_4$ use one reverse sum $C_jR^{5/2}$ and three forward sums $C_jR^{-3/2}$. For $V_4$ use the child normalization (5) with **four** forward sums. A contraction of the four-slot row to two belongs to the forcing of the next row. In the opposite-type $W_2$ the constant is absent, and the derivative coefficient is bounded by $C_j q_{f,s+1}$ times its norm by the finite test and the two moments. The fully zero part gains $C_j/R$ as in Loop section 4. The derivative part costs $C_j R$ before multiplication by the small frequency. The outgoing wave restoration uses the flat derivative stencil with denominator bounded below by $1/2$ by Flow (4), hence a bounded factor by the two moments. The last mass row has homogeneous reading zero **after** summing the children. The weight $x_s/x_{s+1}$ in transferring a response is at most one.
* To recover an exponential rate from a finer one use $C_* a'\le R a$ as in Stationary (3), increasing $C_*$ for the finite number of endpoints in the row. The upper bound on $a'$ pays all end and curl displacements. For the flat leading pair one can keep a pre-ratio rate at each index, because its forcing is just the open image of the matching pair and the new projected pair. At the two neighboring indices fix these rates first, then take the ratio also above their required quotient. This gives a pre-ratio bound for that row at both ends of the step. All remaining forcing terms are products of the earlier rows, with derivatives of the gapped rectangular inverse, the fixed slice inverse and a finite number of path moments. For the product with $W$ fix one slot of $W$ by a crossing contraction from $F$ as in Loop section 4. This leaves no unattached translation sum. For the first response term from $\beta_{s+1}^{-1}Q_s$ use $x_s/|\beta_{s+1}|\le C$, also at a restart. Thus each forcing has some finite bound at a positive rate once the earlier rows are bounded. Stationary derivatives through degree two require only the previously bounded gauge and displacement data.
* Impose coefficients below $1/4$ in (7) and allow doubling of the rate in a homogeneous step before the chosen target rate. The same recovery proof as Stationary section 2 applies in list order. Namely choose target rates and four times the corresponding forcing bounds within an index first. After a transition from its next index start at any smaller admissible positive rates and finite radii. While an earlier row is being recovered propagate the later ones for that finite number of steps. Once earlier rows are in bounds the radius after $p$ steps is at most $4^{-p}$ times its starting value plus one third the target bound, and its rate can reach the target by finitely many doublings. Take the plateau longer than all recovery lengths. Include every intermediate constant and reciprocal rate in the delay list of Flow. The torus comparisons of Tree section 4 then use the summation estimate of [Periodic comparison (4)](simple_periodic.md), with the path-length gain $e^{-c'_j n_s}$.

Consequently all unweighted tree rows have bounds $C'_j$ at the retained rates, and
$$
             \|W_s\|+\|V_s^o\|+|\zeta_s|+|\alpha_s|
                                    \le C'_j/x_s .                   \tag{8}
$$
This argument uses no uniform open-pair inverse over all orders. It needs positive rates and finite bounds at the index in question, including the finitely many recovery steps. In the marked expansion below, a notation $p_s$ allows a fixed number of products of these constants, ratios, slot weights, frequencies inverted and powers of $1+b_{s+1}+S_{x_{s+1}}$ of the prescribed finite orders. By delay we may impose $p_s\le x_s^{1/32}$ for the products in any one error estimate. Similarly take the individual endpoint constants of section 3 below $Z_s^{1/100}$.

## 3. One open line and the logarithm

Take the mass-minus-wave functional of Pole (4), with the divisor $4d$. In its notation, for a variation $\delta K$ of the centered two-source function at mass $\mu$, put $\mathcal D=K_0^{-1}$ near the punctured origin and $\mathcal R=-\mathcal D\,\delta K\,\mathcal D$. The functional is the real part of
$$
      \frac1{4d}\operatorname{Tr}
        \left(\partial_\mu\mathcal R(0,0)
                       +2i\gamma_0\partial_{p_0}\mathcal R(0,0)\right).
$$
It gives zero on a common exterior wave change and one on the mass tangent. Indeed $\mathcal D(p,0)=i\slashed p/2+O(|p|^2)$ by Bands, and $\partial_\mu\mathcal D(0,0)=1$ by the constant transmission (5) at tree order. Pole sections 2–3 control the local two- and four-slot corrections, with the same bounds on a fixed index by (8). Denote their scalar by $P_s^{\rm loc}$ and the Gaussian gauge scalar with slab cut $|k_3|>b$ by $J_s(b)$. In this paragraph $J_s(b)$ is a scalar function, distinct from the order index. Then
$$
 \begin{split}
      \alpha_s&=P_{s+1}^{\rm loc}-P_s^{\rm loc}
              +\beta_{s+1}^{-1}u_s^{\rm m},\qquad
      u_s^{\rm m}=\lim_{b\downarrow0}
                         \{J_{s+1}(b)-J_s(Rb)\},\\
       |P_s^{\rm loc}|&\le C'_j/x_s,\qquad
              |J_s(b)-B\log(1/b)|\le C'_j\qquad(0<b\le1).
 \end{split}                                                         \tag{9}
$$

For the first line use Step (2)–(9) for the **single ordered pair** of indices. Its two Gaussian evaluations require the exact stationary Hessian relation and rooted-gradient identity of November Theorem 8.1 at that step. With the coarse translation character restricted by $\operatorname{dist}(k_3^{\rm cell},2\pi\mathbb Z)>Rb$ the joint law factors either into the transverse fine field and root-gauge and noise variables, or into the coarse field and the independent gapped fixed-output noise. These are identities on the cut space. The external rotations in the first evaluation have zero pole test, and omitted nonprincipal slabs vanish at fixed ratio as the cut decreases. In the second evaluation the correction from removing the cut on the gapped block is bounded by $C'_j\int_{|k_3|\le Rb}(1+|k|^{-2})\,d^4 k=O_j(Rb)$ as in Step section 4. The potential mean of a Lie algebra coordinate at the quadratic stationary correction is invariant under the adjoint and is zero. In the unnormalized logarithm the fixed-output block gives (6), including its product difference, before removing $\alpha_s F_s$. The coarse block uses the **incoming** $\beta_{s+1}^{-1}$ as does the fine block. The proof applies with the actual open column because (2) of Bands is the exact identity of the two free graphs, with the principal alias normalized for this particular $R$. Auxiliary period limits are taken before the soft momentum and cut limits at each fixed step.

For the second line choose an orthonormal real basis $X_a$ for the reading metric. Put $T_a=-i\,\operatorname{ad}X_a$. The linear vertex at the origin is $i\gamma_\nu T_a/2$, by differentiating the endpoint gauge identity on covering paths in Gauge (3). One has
$$
                   \sum_a T_a^2=\mathcal C\,1_d
$$
by the adjoint trace and simplicity as in Flow (1). The covariance at small momentum is $|k|^{-2}1+O_j(|k|^{-1})$ by its unit curl metric. Thus in Gauge (4), with $\omega=k/|k|$, the two derivatives of the pole numerator have leading matrices $4\mathcal C\,1/|k|^4$ and $i\mathcal C(\gamma_0-2\omega_0\slashed\omega)/|k|^4$. Every other term is bounded by $C'_j |k|^{-3}$, since a derivative of the soft middle inverse is required for the fourth power. The traced coefficient is
$$
        \mathcal C(4-2+4\omega_0^2),\qquad
        \frac{2\pi^2}{(2\pi)^4}\mathcal C(4-2+1)=B .
$$
The slab in a shell of radius $r>b$ removes $O(b/r)$ of the angular integral, with bounded sum over dyadic shells. There is no Majorana vacuum factor $1/2$ on this **open** adjoint line. The coefficient equals the full one-loop running slope of Flow, including the fermion contribution there.

## 4. The actual marked histories

We specify why (9) can be used for (1), whose positions and masks are fixed by Columns. Work first with a second, equally exact arrangement of terms, following Match sections 1–4. Put $y=x_{s+1}$ and $g=y^{-1/2}$ here. Use the norms of Flow with the **actual** distances, profile orders and regular derivatives at this step. A long-distance comparison tail $C'_j e^{-c'_j b_s}$, a missed short Gaussian test with exponent $-c'_j S_y^2/(1+b_{s+1})^{C'_j}$ and the fixed flag prices can be taken below $g^p$ at any specified fixed $p$. The constants are included in delay. For the tails this follows from $b_s=\lceil\log^2 x_s\rceil$, and for the other two from the bounds in Flow section 4. In this section $b_s$ always denotes the cover radius.

Form the realizations $\widehat F_s^o,\widehat V_s^o,\widehat W_s$ of Match section 1. Use the flat transports and based curvature completions for the first two jets of $F_s^o$ in the ambient space, cut the kernels at a small fixed multiple of $b_s$ in length and include the good masks. Correct the mass readings to the prescribed pair and zero respectively, and the wave by the actual finite test. Use the two kinetic copies and their signed flag compensation in Flow. The frequency at the **outgoing** level satisfies $q_{f,s}\le e^{-L(J_s)}$, so the pair of copies of length $\lceil L(J_s)^{1/3}\rceil$ has the bound of Match even after the cover weight. We may increase all ratio lower bounds to fit the fixed short rectangles of either neighbor. Under the parent projection the previous long copy has diameter divided by $R$, which is its own incoming ratio. The band projection, direction moments and $J_s+1$ derivatives of the completions cost only fixed powers of path length at the order in question. Every positive geometric derivative in the comparison of the tree with its flat term carries the small threshold. In particular
$$
 \|\widehat F_s^o\|\le C_j h_s^2,\qquad
 \|\widehat V_s^o\|+\|\widehat W_s\|\le C'_j/x_s .                   \tag{10}
$$
The first coefficient can be fixed before the ratio by the flat-pair estimate of (7) and delay of the positive-order contributions. Choose the short-order and leading constants for **both** adjoining indices before each ratio.

Write the unmarked positive-degree regular part as $\widehat W_s+\mathcal E_s$ and the unweighted normalized mass column as $\widehat F_s^o+\widehat V_s^o+\mathcal H_s^o$. The latter remainder includes the marked exceptional arrays. Keep all unmarked scalars, the exceptional packings and the exact indicators, including in differences with a changed placement. The mass remainder has zero constant reading and the regular wave remainder has zero short coefficient and zero finite wave response. We explain the use of the estimates (5)–(8) of Match here.

1. The independently transferred pair at zero gauge order has two equal-type opens. Pull its constant part out **after** putting the common masks on the same integration domains. It cancels from connected terms with a second vertex, including an arbitrary input scalar through second order. For a large scalar support split its cover at $(1+b_s)^2$ as in Match section 2, using the spare exponent beyond that and the common Gaussian marginal inside it. A deleted profile costs the guard or Gaussian gain above. The cancellation uses the same marginal in the product of means and the joint expression. Taking it for different tested fields would be invalid.
2. For the remaining terms of order at most two, the two derivatives at the stationary tree are the ones of $F_s^o$. At fixed tags the subtracted linear means leave the connected covariance, summed along a Gaussian pair. The ideal linear conditional mean of the marked kernel is independent of the tree by the change of root-fixing slice, as is the unmarked mean. Only overlapping tag neighborhoods can contribute to the covariance of the errors. Their number is polynomial in the cover radius at fixed order. The flat order-two term is therefore (6), with the kinetic change taken at the actual wave before estimating its difference from $\zeta_s$. Terms of higher order cost $p_s g^3$ by the absolute expansions of Match section 2 and the corresponding integrated estimates of Flow. These bounds apply to differentiated terms through the prescribed order, since the Gaussian derivatives use the neighboring fixed polynomial powers of the read lengths and keep the same tests. The full unmarked vertices, including arbitrarily many slots, use the two ordered contraction lists of Flow. The color growth of the finite open part is included in (10). There is no change of the support of a failed test.
3. A principal occurrence of $\mathcal E_{s+1}$ keeps the inherited placement and the two zeros, so costs $C_j/R$ before the bounded short restoration. A second hit costs $p_s g$ times its norm. The wave error is divided by the finite response of modulus above $1/2$ with the weight $h_s^2$. The principal mass remainder uses the zero-reading estimate of Columns including the flag part, followed by (5) and division by the new mass reading. Its cost is at most $C_j/R$. In these bounds shifts of the two slot weights at a transition or on a ramp cost at most four for the pair. Arbitrarily many slots have $h_s\le h_{s+1}$ and keep the original per-slot estimates. No power of $p_s$ multiplies the leading remainder in either estimate. The unmarked positive-degree comparison contributes at most $C'_j(1+b_{s+1})^{C'_j}/y$ to the scalar estimates, below $w_s/R$ after delay. Scalar reset and the real flags can thus be continued as in Flow.

Consequently if $\widetilde\lambda_s$ is the new signed pair reading in unweighted units, one has
$$
 \begin{aligned}
  \|\mathcal E_s\| &\le (C_j/R)\|\mathcal E_{s+1}\|+p_s g^3 ,\\
  \|\mathcal H_s\|+|\widetilde\lambda_s-1-\alpha_s|
     &\le (C_j/R)\|\mathcal H_{s+1}\|+
                          p_s\|\mathcal E_{s+1}\|+p_s g^3 .
 \end{aligned}                                                       \tag{11}
$$
In the second estimate one first reads before division. The output error controls the reading difference after division by $h_s^2$, and multiplying it by $\widehat F_s+\widehat V_s$ costs a pre-ratio constant by (10). The product of $\alpha_s$ and $\widehat V_s$ is absorbed. Use the bare raw pair at $N$ with zero remainder there. Taking both leading constants below $1/4$ gives
$$
 \|\mathcal E_s\|\le x_s^{-11/8},\quad
 \|\mathcal H_s\|\le x_s^{-5/4},\quad
 |\log\widetilde\lambda_s-\alpha_s|\le C y^{-5/4}.
$$
Indeed $p_s\le y^{1/32}$ and the logarithm adds $O((C'_j/y)^2)$ by (8). The reexpression uses the same actual fitted wave and gauge coefficient, since the paired-line logarithm on a common weak neighborhood has not changed by any of the compensations. These two tests there are intrinsic by Vacuum section 4. This is an additive rearrangement of the full integration, not a replacement of the physical weight in the rest of its domain.

Finally undo the divisions for the uniform perturbation. After the factor (5) both products of readings multiply normalized representations of exactly the same tangent to the occupied ket. As in Witness Lemma 3 test two open slots on the flat links at $\pm\pi(1,1,1,1)/n_s$ and average. For short terms the test differs from the constant reading by at most $C'_j/n_s$ times the moment bound. For the second representation the long part costs $C'_j/x_s$ by (10)–(11). For the original normalized pair let $q_s^*$ be the norm outside short regular entries with at most two slots, in units of the normalized columns of (1). These outside entries have zero reading, and their inherited cost after normalization is $C_j/R$ times that norm. A leading principal mark leaves only opens or internal contractions on the short rectangle and is still short. All other pieces use a second vertex, a wave, a mask error or a length tail, with costs at most $p_s g$ by Powers section 1 and Witness section 5. The short output rectangle uses bounded cover with either order. Thus $q_s^*\le q_{s+1}^*/2+p_s g$ and $q_N^*=0$ with the bare interpretation. In particular $q_s^*=O(x_s^{-2/5})$. At flat links no flags occur. The $h_s^2$ in the unit reading cancels the two slot weights on passing to unweighted pairs. Hence
$$
  \frac{\prod_{s\le j<N}\lambda_j}
       {\prod_{s\le j<N}\widetilde\lambda_j}
      =1+O(C'_{J_s}/n_s+x_s^{-2/5}).
$$
This is an endpoint comparison, made **twice** for a general interval. A bounded error at every step would not prove (2).

## 5. Interval sums and restarts

Put $\ell_j=B_g\log L_{j+1}=x_{j+1}-x_j$. By Flow and delay,
$$
  c_0\le\ell_j\le C u_j^{1/10},\qquad
   |\beta_{j+1}-\beta_j|\le C Z_{j+1}^{1/100},\qquad
   |\beta_{j+1}^{-1}-\beta_j^{-1}|
                             \le C Z_{j+1}^{1/100}/x_j^2.              \tag{12}
$$
For the bound on one step use also the two endpoint estimates in Flow section 3. Increase delay for the fixed product lists if needed. With the positive cut at $t$ set to $b$ and the cut at $j$ set to $M_{j,t}b$, telescoping in (9) **before** sending $b$ to zero gives
$$
          \left|\sum_{s\le j<t}(u_j^{\rm m}-B\log L_{j+1})\right|
                                   \le C Z_t^{1/100} .
$$
The same bound for $\beta_{j+1}-\beta_j-B\log L_{j+1}$ has the additional sum of $d_j=(\log x_j)^{1/100}/S_{x_j}$ by Flow (2). Separate those individual corrections before summing by parts. Against $\beta_{j+1}^{-1}$ the endpoint errors contribute at most
$$
         C Z_s^{1/100}/x_s+C\sum_{j\ge s}Z_{j+1}^{2/100}/x_j^2 .
$$
The remaining errors contribute at most $C\sum_{j\ge s}d_j/x_j$. With $v=\log\log y$ the integral bound on the latter uses $\int_{\log\log x_s}^\infty e^{-v^2+1.01v}\,dv$. The Taylor error of replacing $(\beta_{j+1}-\beta_j)/\beta_{j+1}$ by $\log(\beta_{j+1}/\beta_j)$ is summable with the first bound. Add the two endpoints of $P^{\rm loc}$, the summable errors $C x_{j+1}^{-5/4}$ of (11), and the two endpoint comparisons. This proves (2).

For the derivative proof it matters that (2) concerns **any suffix** on its own real fit. Write $\mathfrak r_s=x_s/Z_s^{30}$ and let $c_s$ be the fixed centers of Flow. At any level $q$ solve
$$
    \beta_t=c_t+\eta+\sum_{q\le j<t}\Delta_j,\qquad q\le t\le N,
                      \qquad |\eta|<\mathfrak r_q/2.                  \tag{13}
$$
This is precisely the contraction in Flow section 5 with lower sums omitted. It maps the trial disks into themselves, the fixed point is holomorphic, and the previous estimates on the suffix hold at each real $\eta$ in that interval. In particular $|\beta_s|\asymp x_s$, and the finite differences (12) are unchanged. At the original solution $|\eta_q|=|\beta_q-c_q|\le\mathfrak r_q/4$ on the test interval. The differentiated sums of the Cauchy bounds of Flow give
$$
          |\partial_\delta(\beta_t-\beta_q)|
                         \le1/(399 Z_q)\quad(q\le t\le N).           \tag{14}
$$
This proves the assertion on $\beta'_\infty$ by taking fixed levels first.

Set $E_q=\sum_{q\le j<N}\big(\log\lambda_j-\log(\beta_{j+1}/\beta_j)\big)$. Split the sum at levels $p_0=q$, $p_{a+1}$ the first subsequent level with $x_{p_{a+1}}\ge2x_{p_a}$, truncating the last block at $N$. On a block starting at $p$ the holomorphic sum in $\eta_p$ costs at most $C x_p$ on the disk of radius $\mathfrak r_p/4$ about the original value, by (1), (13), and the lower step increment. Its real-diameter bound is $C e^{-c u_p^2}$ by (2). Apply Trace Lemma 6, the two-constants estimate in the half disk followed by Cauchy on the circle of relative radius $1/Z_p$. Indeed a diameter bound $\epsilon$ and disk bound $M$ give the derivative bound $C Z_p\epsilon(M/\epsilon)^{2/Z_p}/\mathfrak r_p$. The last power is bounded here. Multiply by the bounded $\eta_p'$ and sum the dyadic blocks. Since $\sum_a x_{p_a}^{-1}\le2/x_q$, absorbing the fixed logarithms gives
$$
             |\partial_\delta E_q|
                        \le C x_q^{-1} e^{-c' u_q^2} .                \tag{15}
$$
This proof differentiates a block sum that is already matched. Differentiating individual leading errors with unspecified dependence on the coupling would not give (15).

## 6. Evaluation and fixed-bare derivative

The plateau condition of [Schedule short distances section 1](../overlap_schedule_short_distance_dec26.md) can be imposed for the constant-weight part of each index. Take its terminal $x_s$ at least the cube of its initial value, in addition to all recovery lengths. Thus for all large indices the interval of values from the square of that initial value through three times its square is entirely interior, since $4K_q$ adjacent steps change $x_q$ by at most a polynomial in $u_q$. The equality $\log(1/a_q)=\log n_0+(x_q-x)/B_g$ then gives the claimed windows of $T$. Each fixed finite extra prefix of Vacuum leaves infinitely many such windows.

Put $\rho=r/a_q$ on an interior interval. For $f_\rho(y)=f(y/\rho)$ the relevant scaled norms are at most $C L_{q+1}^{C}$ and the separation is at least a fixed multiple of $1/L_{q+1}$. Here is the uniformity check in Short distances. The crossover $K_0$ in its section 2 is still $O(u_q)$ since $\log L_{q+1}\le C u_q^{1/10}$ and the new cover gain is $c M_{q,s}^{19/20}/(L_{q+1} b_q)$. The polynomial powers of the inverse separation and the scaled seminorms in its section 3 are absorbed by $P_q^C=e^{C u_q^3}$, also in the final separated Riemann sum and after dividing by $\rho^2$. No change of the internal order takes place in that section. It follows for the normalized pair at $q$ that
$$
   h_q^4\,\omega_A\big(O^{[q]}(v;f_r)O^{[q]}(v;g_r)\big)
     =\rho^2(b_{fg}+O(e^{-c u_q^4})),\qquad
   b_{fg}=\frac{2d}{\pi^4}\iint \frac{f(y)g(y')}{|y-y'|^6}\,dy\,dy'.  \tag{16}
$$
The sign of $\mathsf M$ is immaterial for this pair. The two mixed chiral contractions give $d$ each by the two-component determinant of the spin kernel, with zero same-sign contractions. The scalar disconnected product is zero by charge. Equation (16) also follows for general smooth tests separated on a compact set by Fourier expansion with cutoffs, using the polynomial seminorm bounds. From Columns and (1) the exact reference change on this line is
$$
        O(v;f_r)=a_0^4 M_{0,q}^{-1}
              \frac{h_q^2}{h_0^2}\frac{\beta_0}{\mathcal K_q\beta_q}
                                      O^{[q]}(v;f_r).                 \tag{17}
$$
Thus the factors at $q$ cancel. Use $M_{0,q}^{-2}\rho^2=r^2/a_0^2$ and $\beta_q/T\to B$ by Flow (2). This proves (3).

To prove (4), fix $q$ and take $N\ge q+4K_q$, then let $N\to\infty$. For fixed bare coefficients the two single insertions on the left of (16) have to be multiplied by **one forward product** $\prod_{q\le j<N}\lambda_j$ each, times constants independent of the varying displacement. Indeed the unweighted bare stencil has coefficient $h_N^2$ on the normalized column. The conversion from the column at $N$ to that at $q$ follows by inverting (17) with endpoints $q,N$. All changes of $h_s$ and spacings are fixed. This uses the parity-even scalar line at the **bare** end, so even a possible mixing of the two charged signs at $m=4$ does not enter. The other part of the derivative is that of the value of the normalized pair in (16), **including** its changing column representatives.

Here are the analytic estimates for that part. Use the products of Columns with just these two separated weight-three insertions. The holomorphic arguments, with tests and tags fixed, follow from the marked integral bounds of Flow and Columns and the finite inverses of the lifted matrices. Since the two labels are separated, there is no coincident counterterm in this evaluation. Decompose the value at finite cutoff into the sum of extracted connected pair scalars and the terminal contribution as in Trace (24). In the units on the left of (16) divided by $\rho^2$:
* The sum over levels $s\ge q-K_q$ is holomorphic in the restart (13) at $q-K_q$ and bounded by $P_q^C$ by Short distances section 2. At real arguments its difference from $b_{fg}$ is $O(e^{-c u_q^4})$. Indeed the window calculation of its section 3 uses only these steps, including the estimate for changing the start above $q+2K_q$. All comparison estimates there are on the real trial range with $\beta_s\asymp x_s$ and the bounded changes in (12). The leading Wick comparison for the mass has only the factor $h_q^2$ per field. The contribution omitted at $q-K_q$ is $O(P_q^C M_{q-K_q,q}^{-29/10})$ by the summed bounds just before the final evaluation. Apply the two-constants estimate of section 5 with relative radius $1/8$ to the difference. The logarithmic gain in $u_q^4$ dominates $C u_q^3$. The derivative is $O(e^{-c' u_q^4}/\mathfrak r_q)$, using $\mathfrak r_{q-K_q}\asymp\mathfrak r_q$.
* The scalar at $s<q-K_q$ is holomorphic in the restart at $s$, with bound $P_q^C M_{s,q}^{-29/10}$ on the corresponding disk. This uses the estimate in total norm, with no sum over a whole physical period. Sum its Cauchy derivative after division by $\mathfrak r_s$, using $\mathfrak r_q/\mathfrak r_s\le 1+C\log M_{s,q}$. The sum is $O(P_q^C M_{q-K_q,q}^{-2}/\mathfrak r_q)$.
* In the terminal contribution the numerator is bounded by $C_i P_q^C M_{0,q}^{-29/10}$ on a fixed disk in $\delta$ by the same bound and Vacuum (5), with $i$ fixed. Its denominator $D_{A,i,N}$ is bounded away from zero on a sufficiently small common disk about the given real point for large $N$, since its limit is positive there on the real axis at that point and convergence is locally uniform. The Cauchy derivative of the quotient obeys the same bound with a changed constant.

Thus the derivative of the normalized value is $o(1/x_q)$ in these units. Since $b_{fg}>0$, (15) and the two forward products give
$$
        \frac{\partial_\delta G_N(r)}{G_N(r)}
           = 2\frac{\partial_\delta\beta_N}{\beta_N}
                  -2\frac{\partial_\delta\beta_q}{\beta_q}+o(1/x_q)
$$
for $N$ past the stated onsets at fixed $q$. Equations (12)–(14) and Flow (2) give (4). This proof is intentionally silent about derivatives at a zero of the limiting antiperiodic denominator. It uses no limit through such a zero.

[Finite checks](check_simple_running.py) exercise the angular factor, two-slot normalization, variable step sums and derivative comparison in a finite model.
