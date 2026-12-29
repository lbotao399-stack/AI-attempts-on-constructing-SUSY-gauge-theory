# An inverse-coupling estimate for the passive subtraction

This strengthens [A single passive spinor (8)–(9)](passive_spinor.md) on the increasing schedule. We retain that note's hypothesis and the original unmarked fit. All finite choices can be made before the ratio or the delay at the indicated index as in the cited inputs. We give the estimate also for the propagation of its one remaining scalar channel. The distinction between the coefficient in bare comparison units and the **size** of its reference is important here.

## 1. Result

Use the top plateau of [Coefficients (1)](../overlap_equation_coefficients_dec27.md) and the constant-stretch choices of [Transport (3)](../overlap_channel_transport_dec27.md). Keep the assumptions and their November inputs at [the same revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4f1d27a7d3976f57f302915fe5a06e3c4f1ae959). Use $x_s=x+(11/(3\pi^2))\log m_s$, $S_s=\exp((\log\log x_s)^2)$, $t_s=S_s/\sqrt{x_s}$, $b_s=\lceil(\log x_s)^2\rceil$ and the prescribed $h_s$. Write $\beta_N$ for the actual bare inverse coupling before subtracting the collar slope. For the scalar (8) of [Single spinor](passive_spinor.md#3-a-scalar-fit-with-a-relative-error), in the plus output and the opposite reflected output,
$$
       \boxed{\displaystyle
                   |\theta_N|\le C S_N^{1/4}/\beta_N .}             \tag{1}
$$
It is identically zero in the current charge. Further for every interval $s_0\le i\le u\le N$,
$$
   \boxed{\displaystyle
       e^{-C S_u^{1/2}}\ \le\
       \left| H_{i,u}^{1/2}\frac{t_u}{t_i}\,\mu_{i,u}\right|
                            \ \le\ e^{C S_u^{1/2}} .}              \tag{2}
$$
The constants do not grow with the length of the top plateau. Hence in (1) one may use $C_\eta\beta_N^{-1+\eta}$ for each $\eta>0$. The factor in (2) can be bounded by $\exp(C_\eta x_u^\eta)$, which still allows growth faster than every power of $x_u$. Thus (1)–(2) are not enough for absolute decay of the same-chirality term in [Single spinor (11)](passive_spinor.md#4-the-full-measured-comparison).

## 2. Stationary comparison with one external end

We detail the changes to [Stretch sections 1–3](../overlap_channel_jets_dec27.md), [Jets sections 1–4](../overlap_regulator_jets_dec27.md) and [One step sections 1–4](../overlap_channel_step_dec27.md). Write $C_j$ for constants before $L=L(j)$ and $C'_j$ for finite constants allowed after $L$ and before the delay. Use [Regular (1)–(2)](../overlap_channel_regular_dec27.md), including its finite list of delays. The bare kinetic and gauge equations have their original centered prescriptions, including all partial contractions at startup.

On an interval $[i,u]$ of constant $j,h$ with $x_u\le2x_i$, first take $u<N$ and start with the compact representative (2) of Single spinor at $u$. At a second use take $u=N$ on the top plateau and start with $G_N$ there in charge plus. We now call the latter input $G_N^{\rm raw}$ to avoid a conflict with the stationary list below. Take out the divisor $1/t_u$ from the marked coefficients. The following two lists suffice.

* $G$ has **one external end and no ordinary ends**. Take degrees one to three in ordinary link logarithms, with no explicit inverse coupling. At the regular start use the jet of the compact curvature. In the bare equations only the first equation can have such an input, from the insertion of $\omega$ in the charge-plus kinetic term. At identity the curvature vanishes. Its linear reading is zero since $D(0)=0$ on a constant external spinor at flat links. The second equation has no unsuppressed charge-plus force, by [Rows (3)](../overlap_complete_breaking_dec26.md).
* $Q$ has one external and **two ordinary** open ends. Keep only the flat term with its inverse coupling. It can start in the overlap variation on a cubic with the other two slots in their centered order. The coefficients of the three choices are obtained by exterior differentiation of the ordered word. Include one projection of the ordinary ends in the original flat band for the transfer, with the raw convention of [Integrated section 2](../overlap_regulator_step_dec27.md) at first use. The one-external-end terms from (9a) and any internal ordinary pairing have zero flat value by color and are covered by the step error below. In particular the two remaining slots of a cubic are not discarded on the ground that there is no constant one-end reading.

Through each step at zero wave compose $G$ with the stationary fine field and the actual external path column, through degree three. This column has no occupied inverse. Its zeroth order is the box kernel of Single spinor (4), with higher orders the transported product on the regular paths in the common frames. Transfer $Q$ through the two flat ordinary open ends and the flat external end. Add to it
$$
            \beta_{s+1}^{-1}\mathbb E\{G_1(Z,0)W_1(Z,0)\}           \tag{3}
$$
on the step $s+1\to s$, with the marked end preceding the two unmarked ends. Here $Z$ is the same centered slice Gaussian, $G_1$ the linear marked term including the child sum, and $W_1$ the linear unmarked occupied difference, as in Stretch (2). The coefficient is positive with this exterior ordering. There is only one cross term in the first covariance of a mark with an unmarked vertex. There is no independent copy of the slice noise on the external path. Use the ordinary child sum and then multiply **both lists** by $L^{1/2}$.

Use the true-length kernel norms of Stretch, with a cubic moment and small exponential of the total length to the root. At each fixed derivative order take the smaller positive rates before summing the interval, as there. We claim the following bounds at $s=u-m$. The first line uses the unit reading of the regular start in ordinary units. The second is for the bare equations.
$$
 \begin{array}{c|cc}
            &\text{ordinary linear reading of }G
                          &\|G\|+x_u\|Q\|\\ \hline
   \text{compact start}&1 &\le C'_j\\
   \text{bare equations}&0&\le C'_j L^{-m/2}.
 \end{array}                                                       \tag{4}
$$
Consequently with the **unmultiplied** child sums at the bare start the bound is $C'_jL^{-m}$.

For the proof use the linear potential tensor in potential coordinates. It vanishes on gradients by the zero flat value and gauge covariance. The constant curl factor is $L^{-2}$ in ordinary units, up to gradients, with the exact polynomial test of Columns and Stretch. The flat external constant factor is $L^{-5/2}$ on every child by the residue calculation. The product with $L^4\sqrt L$ is one. Subtract the compact linear representative of the reading to estimate the remainder. For a constant profile expand the deterministic potential through the linear part with $C_j L^{-3}$ error modulo the polynomial growth in true length. In the surviving curl term replace the external position by the child root, at relative cost $C_j/L$ with that growth, by the first difference of two convoluted boxes in Single spinor (4). The remaining product is the zero reading. A nonconstant profile costs the same relative factor. The moment and exponential on the inherited displacements are at most $C_j(1+r/L)^3 e^{C c' r/L}$, apart from the attached row weights, with $r$ the input length and $c'$ the rate. The flat external end has finite displacement at most $2(j-1)$ in coarse units from the parent. Thus the new row has no loss of rate, and the diagonal bound on the unread norm is $C_j/L$.

To represent higher tensors subtract the completed lower orders using based circulations and parallel transport of the passive slot to its root. The first remaining tensor at each order annihilates gradients separately by differentiating covariance. Use the same based curvature conversion as Stretch section 3. It is only applied to the **generated** terms. For an inherited order $k=2,3$ the diagonal coefficient is at most
$$
              C_j L^{1/2+4-5/2-2k}=C_j L^{2-2k}.
$$
For the new terms differentiate the actual path on the common chart, at most twice because at least one link argument already occurs. There are at most $2(j-1)(L-1)$ elementary steps in its displacement, with the read sets and rotations of [Auxiliary section 3](../overlap_microscopic_marks_transport_dec26.md). All terms in a fixed derivative of this finite product have a fixed-ratio bound, with the additional polynomial in the distance to the root paid by a fixed decrease of rate. Changes of slice act by the two endpoint rotations on the passive slot. Thus the stationary response through degree three uses the same stationary Hessian and its first two differentiated solves as Stretch. The only new costs are fixed $C'_j$ in the forcing from lower orders. The regular comparison does not differentiate a decision predicate.

For the diagonal on $Q$ use simply $C_jL^{1/2+4-5/2-3}=C_j/L$ on the three open ends, by the flat external column and the two ordinary end estimates in [Bands](../overlap_schedule_bands_dec26.md). No derivative of a projected passive end is needed. The joined Gaussian in (3) has the connected rooted sum bound $C'_j/\beta_{s+1}$ times the first tensor as in Stretch, using the flat external column in place of the marked open end. The first variation of this column would multiply the zero flat value of $G$. The slice change on this pairing acts equivariantly on the external paths and the two ordinary ends, so it has the same tag-independent cover value. Here $x_u/\beta_{s+1}$ is bounded. This completes the triangular recurrence, in the order one, two, three and $x_u Q$. On the bare start, the first application at the physical cutoff has the differentiated block sums of Breaking Lemma 1 and the raw two-ordinary-end rule. It costs $C'_j$. Every subsequent diagonal coefficient times $\sqrt L$ is at most $1/4$ by choice of $L$. Multiply the norms at step $m$ by $L^{m/2}$ in this case and sum in that triangular order. Only finitely many factors $C'_j$ occur. For the compact start use the same recurrence without $L^{m/2}$ with the constant reading as forcing. This proves (4).

## 3. Comparing to the actual step

Restore $1/t_u$, short lifts and the regular realizations of Stretch section 3. For the external slot only transport is needed, with no band projection. Use the common cut and signed changes of [One step section 1](../overlap_channel_step_dec27.md), also for each displaced path. Cut connected lengths at $\delta_j b_s$ after fixing the ratios. Correct the linear reading to exactly $t_s/t_u$ in the compact case and zero in the bare case below the first push, by the representative of Single spinor (2). The correction and all chart costs beyond the cover jets are $C'_j e^{-c'_j b_s}$ times the list sizes, up to the fixed polynomial allowed by [Regular (2)](../overlap_channel_regular_dec27.md). In the compact case keep the $\sqrt L$ multipliers throughout. In the bare case undo them throughout and start at $N$ with the **full** original marked coefficient. Call these comparison arrays $H_s^0$. The realized norm is at most $C'_j$ or $C'_j L^{-(u-s)}$ respectively away from the bare input, using $t_s/t_u\le\sqrt2$ and $x_u^{-1}/t_u=O(x_u^{-1/2})$.

With $\mathcal T$ as in Single spinor (3), we have
$$
 \begin{aligned}
   \|\sqrt L\,\mathcal T_{s+1} H^0_{s+1}-H^0_s\|
          &\le S_s^{1/8}/x_s &&\text{compact},\\
   \|\mathcal T_{s+1} H^0_{s+1}-H^0_s\|
          &\le C \beta_N^{-1} S_N^{1/8} L^{-(N-s-1)}
                                                   &&\text{bare}.
 \end{aligned}                                                       \tag{5}
$$
This is in the comparison norm of Single spinor. We explain the integration details since errors estimated only by a weak first power would not prove (1).

Take $g=x_{s+1}^{-1/2}$ in this proof only and take the step polynomials $p_s=C'_j(1+b_{s+1}+S_{s+1})^{C'_j}$ of Regular. Divide the estimates in the bare case by the incoming decay factor in (5). The difference with at least one true residual interaction, a discrepancy of cut or gauge tests, or a wave change, has after division by $t_u$ the bound
$$
           C'_j(1+b_{s+1})^{C'_j}
             (\|E_{s+1}\|+|z_s|)+p_s g^3 .                        \tag{6}
$$
Indeed the one-additional-vertex estimate of One step section 2 uses only:

* bounded differentiated ends on the lifted short lists,
* a mark of zero flat value or carrying an explicit $O(x_u^{-1})$,
* the true regular interaction norm with its available derivative order, and the coincident marginal estimate on a union of the two lists.

Here the entire passive path and its derivatives have the fixed-ratio bound on the overlap lists with at most an added fixed power of $1+b_{s+1}$. For the wave the new scalar multiplier has first difference bounded by $C'_j|z_s|$. The first list before division costs $C'_j(1+b_{s+1})^{C'_j}(t_s+t_{s+1}+g(1+|Z|)^{C'_j})$ in that proof, including a differentiated argument, since a varying true path multiplies the curvature list. The second list has factor $C'_j/x_u$. The division therefore costs no positive power of $S_s$ in the one-additional-vertex terms. For contractions on a regular residual input keep the two ordinary end gains of Step, with the geometric sum over high degree there. There is no contraction on the new end. The full true marginal has the derivative bounds of One step on the union before splitting, without a held hard argument. On held arguments, seeds, tail tests, and changes of a successful chart use the original forced estimates of that proof. At the physical startup the finite chain through the marked slot retains all the tests of Single spinor section 2. These facts give (6) without taking an additional derivative on a residual input.

For the zero-wave, residual-free comparison, retain every term of ordinary small-field degree through three, counting each Gaussian or link argument once and each explicit classical inverse-coupling multiplier with degree $-2$. This concerns the Taylor expansion of the marked numerator **with its conditional normalization**, and does not expand the full fermion integral by a propagator inverse at a singular configuration. We use the connected calculation of One step section 3 as follows.

1. On $G$ the mark starts at degree one. There are at most two further positive-degree vertices in a retained term. The normalized connected pairings at fixed tags have $r=q-k\le0$ where $q$ counts classical interaction vertices and $k$ counts Gaussian pairs, since connecting the marked vertex to the others uses at least $q$ pairs. With $n$ external coarse gauge arguments the retained indices satisfy $n-2r\le3$. The case $r=0$ consists of the classical trees giving the stationary fine solution through degree three by One step (4). The tensor to compose in that formula here is the path times the marked coefficient. This differentiation includes fluctuations of the path. Ordinary ends play no role in this tree case.
2. For $r=-1,n=0$, a lone external slot is zero by color on the full cover after summing the conditional terms. With an ordinary unmarked occupied difference, the only possible retained connection at this degree is the flat covariance (3) with its two ordinary slots. More than one such additional vertex would need a second connection and hence $r\le-2$. For $r=-1,n=1$ the factor of one coarse argument or derivative costs $t_s$ up to the fixed powers of $1+b_{s+1}$. All such terms are bounded by $C'_j(1+b_{s+1})^{C'_j} g^2 t_s$ before division. This bound uses the rooted derivative sums of [Integrated section 3](../overlap_regulator_step_dec27.md), with the unprojected column through two derivatives. Higher omitted degrees cost $p_sg^4$ by the same Taylor remainder. In particular if two classical cubics are present, one retains at most seven raw arguments before the two inverse-coupling multipliers, exactly as in One step. Each differentiated small argument keeps its power, including when several output derivatives act on one argument.
3. On $Q$, a contraction of the two ordinary ends leaves an external color covector at flat links and is zero. The fully open flat term is independent of the Gaussian integration, so its connected moment with an additional vertex vanishes. The field dependence of the two ordinary ends, the passive path and the contracted expression starts with a link or its variation. Up to degree three the linear Gaussian displacement averages to zero and the surviving term has one coarse argument or direction. Thus the same $C'_j(1+b_{s+1})^{C'_j}g^2 t_s+p_sg^4$ bound holds on the error from $Q$. At the bare step use the internal contractions and the two linear terms of Supercurrent (9a) exactly once. For the exposed pair choose the raw projection with its pairing or an equivalent raw wedge using Integrated section 2. Each internal term left with just the passive color covector again vanishes at identity, including the closed differentiated trace. The linear terms and the higher remainders satisfy this same estimate by the block-chain derivatives. In particular there is no unaccounted $g^2/t_u$ constant error after division.
4. At fixed placements the lower conditional orders on the full covering lists are independent of slice tags up to $p_s e^{-c'_j b_s}$. For the stationary tensors, the gauge transport of the passive end transforms by the two endpoint rotations. The lower one is absorbed at the marked root and the other is fixed in the output interpretation. For (3) use the linear covariance under the slice change, with the zero constant color covector and the invariant gauge identity on the incoming linear tensor. The flat open terms use the full band only on the ordinary ends. Thus the conditional terms of degrees one and two have the same tag independence used in One step section 3. In the ratio of tag averages, the extra terms through degree three are connected products with these lower terms. Sum the whole common marked list before subtracting its tag-independent value, then use the cut discrepancy and the overlap count of One step. This is where making the true path choices separately in numerator and denominator would fail.

After restoring the divisor the sum of these comparisons and (6) is at most
$$
      C'_j(1+b_{s+1})^{C'_j}(1+S_{s+1}^{1/32})g^2+p_sg^3
$$
by Regular (1), $x_u\le2x_i$ and $t_s/t_u\le\sqrt2$. Use Regular (2) with the extra fixed powers of the lists and the new finite constants. The bound is within $S_s^{1/8}/x_s$ in the compact case. In the bare case use $x_s\asymp\beta_N$, $S_s\le S_N$ and restore the incoming factor. This proves (5).

## 4. Ordered ascent and transport

For (1) use the top interval of $m_*=\lfloor\log M/(3\log L)\rfloor$ steps at $u=N$ from Coefficients (1). Starting with zero difference from the **full** input, transport the residual after previously removed columns. At step $s+1\to s$ record the new reading $e_s'$ after subtracting $H_s^0$, and take out $A_s e_s'$ leaving $R_s'$ unread. By (5) and Single spinor (3),
$$
    |e_s'|+\|R_s'\|
        \le C_j L^{-3/2}\|R_{s+1}'\|
              +C_j C\beta_N^{-1}S_N^{1/8} L^{-(N-s-1)} .
$$
Multiply by $L^{N-s}$ and use $C_j/\sqrt L\le1/4$. This bounds the left by $C'_j \beta_N^{-1}S_N^{1/8} L^{-(N-s)}$. In this recursion $PH_s^0=0$ below the bare end. There is **no** further addition of $PG_N^{\rm raw}$, which the first step already transported. Divide $e_s'$ by $\mu_{s,N}$ to get its contribution to (8) of Single spinor. From the end of this interval continue the unread component $R'_{N-m_*}+H^0_{N-m_*}$ with (3) there. Its norm at that point is at most $C'_jL^{-m_*}$. The inverse factors cost at most $4\sqrt{L_r}$ per step. The further geometric gain is at least the one given by $4C_{J_r}/L_r\le1/3$. Consequently
$$
     |\theta_N|\le
       C'_j\beta_N^{-1} S_N^{1/8}
            \sum_{m=1}^{m_*}(4/\sqrt L)^m
                     + C'_j (4/\sqrt L)^{m_*}.                     \tag{7}
$$
This is a bound on the actual scalar with all regeneration terms retained. As in Coefficients (5), take $4/\sqrt L\le L^{-1/4}$, so the tail before $C'_j$ is at most $L^{1/4} M^{-1/12}$. Delays absorb the constants in (1).

For (2) use any subinterval with the conditions of Transport (3), including the budget $\sum_{s=i}^{u-1} S_s^{1/4}/x_s\le1/64$. Normalize the step by $\sqrt L\,t_{s+1}/t_s$ and put $p_{s,u}=\sqrt{H_{s,u}}(t_u/t_s)\mu_{s,u}$. Compare $A_s p_{s,u}$ to $(t_u/t_s)H_s^0$, so the comparison has reading one. Their initial difference is unread with norm at most $C_j^*$ fixed **before** $L$: the actual column and the initial compact clover representative are bounded in Single spinor section 3. At each step write the difference as $A_s(p_{s,u}-1)+R_s$ with $PR_s=0$. Let $v_s$ be the reading of the normalized transfer of $R_{s+1}$ plus the comparison discrepancy. Then
$$
       |v_s|+\|R_s\|\le(C_j/L)\|R_{s+1}\|+S_s^{1/4}/x_s,\qquad
           p_{i,u}-1=\sum_{s=i}^{u-1} p_{i,s} v_s .                \tag{8}
$$
Choose $(C_j/L)C_j^*\le1/64$ and $C_j/L\le1/4$ in the finite pre-ratio requirements. Thus the sum of $|v_s|$ is at most $1/8$. Restart the comparison on **each** subinterval with the same actual columns. The supremum of $|p_{l,r}|$ on subintervals is at most one plus $1/8$ of itself by (8). Hence $|p_{l,r}-1|\le1/7$ and the inverse costs at most $7/6$. Treat the original first step and changing-index, changing-weight and dyadic-boundary steps separately by Single spinor (7). They have bounded normalized factors and inverses. As in Transport section 3, the number of such individual factors plus greedy intervals is at most
$$
              C(1+\log x_u) S_u^{1/4}\le C' S_u^{1/2}.
$$
Indeed each complete greedy interval except the last of a run uses at least $1/128$ of budget, and $\sum x_s^{-1}\le C\log(x_u/x_i)$ by the reference increments and the bounded endpoint ratios. The ramps and index changes have at most $C(1+\log x_u)$ steps after using the successive doubling convention of Transport. Multiplication proves (2).

## 5. Remaining size problem

For a specified observation level $s$ define
$$
     R_{s,N}=\sqrt{H_{s,N}}(t_N/t_s)\mu_{s,N},\qquad
     d_N=\frac{\sqrt{a_N}Z_N}{h_N t_N\sqrt{\beta_N}} .
$$
Before any further observation or joining the scalar multiplying the unit column $A_s$ in (11) of Single spinor is **exactly**
$$
                    \frac{t_s}{\sqrt{a_s}}\,
                      d_N\sqrt{\beta_N}\,\theta_N R_{s,N}.         \tag{9}
$$
This follows by substituting the definitions and is useful when testing the physical conversion of [Local coefficients section 5](../overlap_local_ward_coefficients_dec28.md). In particular, if $d_N$ stays bounded, a bound on $R_{s,N}$ by $O_s(\beta_N^{1/2-\eta})$ for any fixed $\eta>0$ would suffice for disappearance at this cut. Passing such a bound to varying cuts in the measured problem would also need the column and search estimates. Equation (2) leaves the fixed-cut question open. The factor is a passive external transport, distinct from the active spinor matrix and from the Ward-current wave.

[The finite replay](check_passive_rate.py) tests the stationary divergence cancellation, conditional covariance signs and both ordered recursions. It does not bound $R_{s,N}$ uniformly in a physical continuum limit.


**Later input.** [Absolute decay](passive_decay.md) and the [measured extension](passive_measured.md) use the new parent computation of the relative logarithm. They address the physical size directly with two placements of the passive index. The open question above describes what follows from (1)–(2) here alone.