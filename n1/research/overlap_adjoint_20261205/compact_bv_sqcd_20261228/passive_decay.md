# Absolute decay of the raw spinor contact on separated Ward rows

At the [new input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/604b90f22639bbecd389de90e6640826a342b273), the fitted wave and a curvature mark have a **negative relative logarithm**. We use this to settle the size question in [Passive rate section 5](passive_rate.md#5-remaining-size-problem) on the retained output. A local constant detector is no longer required. We give a uniform estimate along the transport for variable profiles, and then one factor of decay per marked row in an arbitrary separated product. [Measured raw output](passive_measured.md) treats additional elementary observations.

These are conditional statements on the selected massless $SU(2)$ adjoint half-overlap construction. Use the four antiperiodic spin cuts, periodic links, zero angle and trivial imposed center, the original collar, orientation, fixed positive exponent, all ranks and single denominator. Keep the November, increasing schedule, fit, selection and order-of-limits hypotheses of the following inputs.

* [Passive spinor (6)–(11)](passive_spinor.md) and [Passive rate (1)–(2)](passive_rate.md) on the original single substitutions. The rate there concerns the fit in units of the bare insertion.
* [Tree sections 1–2](../overlap_deletion_tree_dec28.md), [Transfer (1)–(3)](../overlap_deletion_transfer_dec28.md), [Product (1)–(6)](../overlap_deletion_product_dec28.md) and [Endpoint (1)–(3)](../overlap_deletion_scalar_dec28.md). Include the strengthened choices of ratios of Product **before** the later choices. All extra pre-ratio requirements below are finite at each index. Apply the two sets together, then set the weights and delays as in Product.
* [External slots (2)–(4)](../overlap_microscopic_marks_transport_dec26.md), [Physical products (6)–(11)](../overlap_schedule_products_dec26.md), [Startup (1)–(5)](../overlap_breaking_multiple_start_dec28.md), [Expansion (1)–(5)](../overlap_breaking_multiple_rows_dec28.md) and [Several breakings (1)–(6)](../overlap_breaking_multiple_products_dec28.md). No new integration or auxiliary normalization is used.

## 1. A scalar gain down to any level

Put $m_s=a_0/a_s$, $M=m_N$, $H_s=M/m_s$, $y=x_N$ and $x_s=x+(11/(3\pi^2))\log m_s$. Write $L_{s+1}=m_{s+1}/m_s$ and $j=J_{s+1}$. The marked coefficient has one passive adjoint slot, no contraction on it, and even ordinary parity. Root it at that slot for this calculation. Initially take the unscaled clover matrix
$$
               D_N=P_+ C^{-1}(\gamma(F)P_+)^T                     \tag{1}
$$
in the fixed convention of [Passive spinor (2)](passive_spinor.md). This is the coefficient of the passive spinor in the transpose order, up to a fixed sign and stencil normalization. In estimates we can keep the whole matrix. Use the reflected formula on the other chirality. Unlike Tree (1), there is no $1-D$ in (1). Both matrices belong to the same rotation channel. The unscaled clover vanishes at identity, has unit linear curl up to the normalization, has the differentiated bounds of a single compact stencil on the regular charts, and has the bare failure bound of Transfer (1). Its starred norm is at most $C_{J_N}$, where $\|D\|_{*,s}=\|D/t_s\|_s$. No constant depends on the length of the fine plateau.

Let $T_s$ be Transfer with the factor $L_{s+1}^{1/2}$, including the actual wave. First transport both spin indices as in Transfer, so their transition signs cancel. On the proper rotation channel, for every $\epsilon>0$,
$$
       \|T_s\cdots T_{N-1}D_N\|_{*,s}
            \le C_\epsilon\, y^{-2/3+\epsilon} x_s^{2/3}
                    \qquad (0\le s\le N).                          \tag{2}
$$
Here and below the top uses the separate raw costs. We explain why the constant is uniform in $s$, beyond the fixed-end statement of Product (3).

Use the recurrence of Product (4) on all constant intervals or their intersections with $[s,N]$. Its proof applies to each subinterval by starting the comparison clover at its upper end and retaining the original unmarked history. The sum of the step errors and squared deviations of $\lambda_l$ is bounded on the full range. The total log cost of resets, endpoint conversions, the wave endpoints and transitions across the ramps is at most $C(1+\log\log y)^{11/10}$ on the full range, also when two more endpoints of a partial interval are included. The increment error in Product (1) is uniform over subintervals. For any $\delta>0$, the indices before $1/(1+j)\le\delta$ contribute a bounded log cost, since this is a fixed finite initial history. For the rest the error of Product (2) is at most $\delta$ times the sum of positive increments in Product (1). These conclusions apply to the family with the increasing plateaus of that proof. Thus the bound before the initial norm is at most
$$
   C_\delta y^\delta \exp\left\{
            (-2/\pi^2+\delta)\frac{\pi^2}{3}\log(y/x_s)\right\}.
$$
Take smaller $\delta$ and absorb $C_{J_N}$ by the delays. This proves (2), including the empty interval. Only the negative **relative** coefficient of [Paths (1)](../overlap_deletion_paths_dec28.md) enters here. The single-path perimeter cost or the scalar wave separately would not give (2).

## 2. Variable spinor profiles

Let $f$ be a smooth dual spin section on the physical torus, with the original sign transitions. Let $D_s[f]$ be the actual transport in the same units, contracting (1) with $f$ at the **original** site and thereafter transporting just the passive spin. Write $D_s^0$ for the transported matrix in (2), $f_s$ for sampling at level $s$. We prove, for any fixed $0<\alpha\le1$ and $0<\eta<\alpha$,
$$
 \begin{split}
  \|D_s[f]-D_s^0 f_s\|_{*,s}
       &\le C_{\epsilon,\alpha,\eta,d}\,
          y^{-2/3+\epsilon}m_s^{-\alpha+\eta}\|f\|_{C^\alpha},\\
  \|D_s[f]\|_{*,s}
       &\le C_{\epsilon,\alpha,d}\,
          y^{-2/3+\epsilon}(1+x_s)^{2/3}\|f\|_{C^\alpha}.
 \end{split}                                                       \tag{3}
$$
Use the equivariant lift to the covering space to define the Hölder norm, with the Lipschitz norm at $\alpha=1$. This is a supremum in the passive site. It is a bound on the **signed** integration before exposing the histories below the cut.

Let $\widehat T_l$ denote the corresponding one-spin transport on nonuniform inputs. The middle inequality of Transfer (1) still holds for it. To see this, sum the probability row at a fixed receiving passive site. In the one-occurrence proof retain the input assigned to each fine passive site until after the regular zero-ordinary-slot estimate there. Its zero value at identity follows from constant color rotations, and its gradient differential vanishes by gauge covariance at that site. These two statements hold for arbitrary spin coefficients and require no translation or rotation symmetry in the assigned site. The full $C_j L^{-2}$ estimate before $L^2$ in Transfer section 1 therefore holds, including the differentiated gauge-vector argument. The terms with ordinary slots, contractions, repairs and wave changes obey the absolute bounds there. **No** improvement for vanishing scalar reading is used on a nonuniform input.

Similarly for the insertion of $f_{l+1}$ at the sending site in $\widehat T_l$ compared with $f_l$ at the receiver, multiply the pre-sum bound by the supremum of their difference in the common lift over the allowed displacements. The change is constant in all gauge variables. The displacement is at most $2(J_{l+1}-1)a_l$ by the actual path bound in [Endpoint section 1](../overlap_deletion_scalar_dec28.md#1-one-fixed-test), including paths with twists. In the outgoing comparison $D_l^0 f_l$ the two spin signs have canceled. In the incoming term one spin sign is exactly the change of frame needed for the comparison on the covering space. Therefore
$$
 \|\widehat T_l(D_{l+1}^0 f_{l+1})-D_l^0 f_l\|_{*,l}
      \le C_{J_{l+1}}a_l^\alpha\|D_{l+1}^0\|_{*,l+1}\|f\|_{C^\alpha}.
                                                                    \tag{4}
$$
This uses the proper matrix proof only on the **unweighted** $D^0$. No profile is applied to the internal slot sums of a fine coefficient after their cancellation.


Expand the difference in (3) by inserting (4) at each level $l$ and continuing it by $\widehat T_s\cdots\widehat T_{l-1}$. The initial difference is zero. For any $\rho>0$ the product of the middle bounds is at most $C_\rho(m_l/m_s)^\rho$, by the pre-ratio enlargement $C_j\le L(j)^{1/j}$ at late levels. Include all the finitely many constants of this use in that enlargement. Also $C_{J_{l+1}}(1+x_{l+1})^{2/3}\le C_\rho m_l^\rho$ by [Physical products section 3](../overlap_schedule_products_dec26.md#3-uniform-bounds-and-the-second-start). After (2), the remaining sum is bounded by
$$
    C\sum_{s\le l<N}(m_l/m_s)^\rho m_l^{-\alpha+\rho}
          \le C' m_s^{-\alpha+\rho}
                        \qquad(2\rho<\alpha),
$$
using $m_{l+1}\ge3m_l$. This proves the first inequality at sufficiently small $\rho$ and then the second. A sharp site restriction at every scale would not give this sum.

## 3. Products before the extra elementary measurements

Use the retained, unmeasured output at fixed $t,d$ of Several breakings, with its complete exterior polynomial and histories. Place $p\ge1$ distinct ordered marks of type (1) on fixed separated supports. At the microscopic end each mark is the coefficient of the single passive spinor $C^{-1}\zeta'$ in the clover, with its own physical profile and factor
$$
                        \frac{Z_N}{h_Nt_N}.                         \tag{5}
$$
Equivalently take (10) of Passive spinor without its fitting coefficient. At the output use the genuine composed substitution on the primed copy. Keep arbitrary other separated original Ward rows, the clover currents of [Several measured rows](../overlap_breaking_multiple_contacts_dec28.md) and physical groups of Several breakings. A group of physical test fields may have its own internal coincidences with the prescribed products there. Require a fixed positive physical margin between each marked support and each other group, as well as the individual margins for any other rows multiplied without an incident prescription. Use fixed smooth profiles on the latter groups. Write $\nu_A$ for the resulting unmeasured coefficient. For every $\epsilon>0$,
$$
          \boxed{\displaystyle
       \|\nu_A\|_{\rm TV}\le
            C_{\epsilon,t,d}\big(y^{-1/6+\epsilon}\big)^p .}         \tag{6}
$$
The constants allow bounded sets in the profile norms, including (3) on the $p$ marks. One can also keep $k$ other, unhit, $Z_N\mathcal E_1$ rows with the extra factor $(y^{-1/6+\epsilon})^k$ under the hypotheses of Expansion (5).

Here is the proof, including the joining estimate. For a pure singleton assign its output to the passive site as above. In ordinary array units, the bound per such site at $s$ is at most
$$
    C_{\epsilon,d}\frac{Z_N}{h_Nt_N}H_s^{-1/2} t_s\,
                     y^{-2/3+\epsilon}(1+x_s)^{2/3}
        \le C'_{\epsilon,d}\,m_s^{1/2}t_s(1+x_s)^{2/3}
                                         y^{-1/6+\epsilon}.         \tag{7}
$$
The factors are respectively the original normalization, removal of the extra $L^{1/2}$ in each step, conversion out of the starred norm, and (3). The last bound uses [Modulus (3)](../overlap_absolute_modulus_dec27.md), $\beta_N\le2y$ and $a_N H_s=a_s$. This also bounds the top bare cost with its separate failures. Divide each marked source in this argument by $y^{-1/6+\epsilon}$. After that division only fixed powers of $m_s$ remain, uniformly in $N$. There is no scalar extraction in a block of positive primed degree.

For the other groups use the finite expansion (3) of Expansion. All outside coefficients are bounded by its (5), on the same fixed detector hierarchy. Each $Z_N\mathcal E_1$ in this expansion carries the claimed additional factor. The physical singleton and sublist bounds are Physical products (6). The seven difference estimates are Expansion (2) and Several breakings (4)–(5), including the zero summations by parts in the arrays. In making this substitution the other marks are held fixed during a root shift. These are finite identities on the centered polynomial in the presence of spectator primed factors. No elementary shift is made on a changed row in this proof.

For mixed terms one can sum the single-site assignments of (7) into the total anchored cost, losing at most $C_d m_s^4$ per marked singleton and the fixed site moment convention. This is harmless **at a joining**, not at every linear step. Equivalently copy each singleton into the ordinary anchored arrays at its passive site before a joining, retaining that site in the cover. The computed singleton does not get another child sum. To check consistency, at fixed gauge arguments both assignments simply sum the very same term over the sending site and path, leaving the passive output index and its read set. The ordinary perturbation expansion is multilinear, so entries can be grouped by that index for the pure one-label propagation and then supplied to the connected expansion. Changes of a local frame use the same guard corrections as Transfer section 1. Do not discard either correction when changing placements. Exterior multiplication is in field order with independent labels throughout.

Consider a set $I$ containing a marked singleton and some other group or another marked singleton. There is no starting contact between those supports. Every contributing connected increment for this set at a sufficiently large $s$ contains a cover between separated groups. Indeed the marked site can move under successive passive transports by at most
$$
           2\sum_{l=s}^{N-1} (J_{l+1}-1)a_l
                    \le C (J_s+1)a_s
$$
by [Endpoint section 1](../overlap_deletion_scalar_dec28.md#1-one-fixed-test). The same supports and enlargements as in Physical products (10)–(11) apply to the remaining reads. Thus the covered distance for two groups is bounded below by a fixed positive number at all sufficiently fine levels, also after the change to the passive root. A ball has diameter at most $C b_s a_s$, so the cover has size at least $c m_s^{19/20}$. With the reserve four to two in the proof of Physical products (10), every such term gains $\exp(-c' m_s^{19/20})$.

For precision, perform the induction of that estimate first on the number of labels, and then downwards from the zero mixed starting term. In the nonlinear forcing use External slots (3) with the total cost conversion only on pure passive singletons, and Physical products (7) on the other factors. Every proper part has cost at most $C m_{s+1}^C$ in the divided units by the preceding bounds and induction. At the raw start the compact clover uses the same failure estimate as Physical products section 3 alongside Startup (5). The only other possible term is the linear image of a mixed block from $s+1$, bounded by External slots (2) with the child count. Use the larger output reserve before the distance gain, as permitted there. All these costs, including a fixed power of $L_{s+1}$, are at most $C m_s^C$ by the delays. Half the gain absorbs them at large $s$. Thus the divided mixed increment is bounded by $C\exp(-c'' m_s^{19/20})$ there. On the finitely many lower steps keep the fixed constants. An equivalent estimate keeps actual supplied child anchors as part of the hit loss when rooting at a passive site. It uses no bound on the ratio between the two signed coefficients at different anchors.

At fixed $t,d$, expand the finite coefficient of the marked exponential, using all the preceding estimates in the divided units. Unmarked sublists retain their prescribed numerical subtractions. The unmarked packing, vacuum ratio and the subsequent fixed history maps are exactly those in Several breakings section 4. This bounds the divided coefficient before any final bra, proving (6). Identifying the finitely many primed copies and applying any fixed retained output maps is bounded in this total variation estimate. On smooth joint tests one may use a finite partition into product boxes with the same margins, then the absolutely summable Fourier expansion with enough derivatives to pay the fixed profile seminorms. For the stated Hölder estimate on the passive tests alone use tensor profiles or a sum absolutely summable in the indicated norms.


## 4. Returning to the raw auxiliary output

Take [Joint (1)–(2)](../overlap_raw_joint_dec28.md) and Passive spinor (11) with just the separated original Ward rows and clover current positions, including both species of auxiliary output at fixed level, and for now **no** additional elementary labels or graph. In particular the comparison is on the actual undivided coefficient after the common vacuum division. The finite numbers involving elementary labels are absent. For each nonempty passive set $S$ in (11) put $p=|S|$. Equations (6) and [Passive rate (1)](passive_rate.md) give
$$
  \left\|\left[
        \left(\prod_{i\in S}\theta_N(U_i)\right)Y_A(S)
               \right]_I\right\|_{\rm TV}
       \le C_{\epsilon,t,d,I}\big(y^{-7/6+\epsilon}\big)^p .          \tag{8}
$$
Here $\beta_N\asymp y$ and $S_N^{1/4}$ in Passive rate is smaller than $C_\rho y^\rho$ for every $\rho>0$. The resulting bound on the raw minus the centered output, with the species sum of Joint on the latter, is $C_{\epsilon,t,d,I}y^{-7/6+\epsilon}$. The error $O(M^{-1+\epsilon})$ from Passive spinor is absorbed by taking a small loss. In the pure current charge the spacing-power bound of that note remains stronger.

This argument bounds the physical coefficient. It does not require identification of a separately fitted **ordinary-ancestor** multiplier with the eigenvalue of the **passive-site** transport. The assignment matters for sharp cutoffs on subsets of descendants. The following [measured comparison](passive_measured.md) uses different estimates for its searches. No statement here identifies an auxiliary shift with a bare contact at a coincident physical position. [Numerical checks](check_passive_decay.py) cover the profile comparison, relative exponent and product powers.
