# Several independently marked equations on the interacting history

The identity for one equation beside a physical polynomial does not justify applying another equation to that identity. The second derivative can hit the first force, its link transport, its deletions and its subtractions. Here we construct the product with **all** the equation labels present from the beginning. We give the rule for reading the microscopic variations and prove an estimate for changing the representatives of the null fields.

## 1. The product statement

Use the simple-group hypotheses, inputs and selected sequences of [Equations](simple_equations.md) and [Normalized Ward equation](simple_breaking.md), including the physical plateaus of [Microscopic words](simple_letters.md). Use the physical integral, same vacuum, sublist choices and formal source conventions throughout. We use the estimates cited there and [Raw subsections 2–3](../overlap_order_marks_dec26.md) and [the startup estimates](../overlap_occupied_startup_dec24.md) at the revision of Start. All interacting bounds below are conditional on those inputs.

Take any fixed number of physical labels with smooth tests, allowing joint tests and arbitrary coincidences. Designate any subset as equation labels. Label $i$ so designated uses a bounded sequence $V_{i,N}\in\mathcal N_{D_{\rm box},N}$ from Equations, of assigned upper weight $\Delta_i$, with its chosen generating basis. The ordinary product $T_N$ uses the physical columns of these vectors including the corrected scalar convention. In a new product $T_N^{\mathcal R}$ replace the designated **singleton** starts by the actual weighted rows
$$
                     R_i=R^{V_{i,N}}
$$
of Equations (7), with their normalizations there. Recompute all incident subtractions by the same recursion. Do not just multiply the bare $R_i$ with the old counterterms. All other sublists keep their old definitions. In particular this construction uses neither an inverse of the ghost map nor division by a row of small norm.

**Conditional theorem.** At each fixed selected period, for any fixed level $s$ and beyond the depth onset there,
$$
  \left\|\mathcal H_s\big(T_N^{\mathcal R}(I)-T_N(I)\big)/\mathcal Z_N
                                              \right\|_{\rm var}
                      \le C_{s,D_{\rm box},I,\Phi} a_N^{1/20}.      \tag{1}
$$
Here $\mathcal H_s(F)$ is the full coefficient density of the marked word at that level before the common vacuum division. Use the variation norm on link and tag histories at that level and below, with the complete finite exterior output in the reference coordinates. In particular the normalized physical expectations agree to this precision, and so do the entries beside arbitrary fixed-level bounded observation coefficients and fixed exterior slot reads. Additional physical spectators with prescribed coincidences can be included in $I$. If they are to form a separate product their supports must be separated from this group. The estimate is continuous in the joint smooth test in the finite seminorms of Columns and Positive products. It is uniform for bounded $V_{i,N}$ in the indicated coordinate spaces. Thus, for iterated convergent choices, all the limiting products including their coincident prescription are actual limits with the normalized **equation insertions**. The vacuum scalar of each even equation can be nonzero after subtraction.

We prove also a stronger difference estimate below. One can independently mark the changes $R_i-\mathcal D_i$, where $\mathcal D_i$ now denotes the actual raw physical singleton of $V_{i,N}$ including its reference units, and take any nonempty set of these differences with its own subtractions. Its divided output has the right side of (1). This permits polarization, including repetitions of the same vector.

## 2. Placing the forces, including at a common plaquette

At the start write a force in a smooth chart on the positive collar and extend the **weighted** expressions by the collar lemma of [Centered BV](centered_bv.md#6-no-inverse-at-a-zero-of-the-weight). The actual product of the forces, without derivatives on other factors, is the product on the positive set times the one common weight, extended by zero at a zero of a used collar. This is a definite convention, distinct from a derivative of the product. For instance on one plaquette
$$
       (R_a R_b w) =
        w\big((R_a\log w)(R_b\log w)+R_aR_b\log w\big)
$$
extends smoothly term by term. The order on the last term cannot be interchanged without the Lie bracket. All derivatives on the other terms, including the Wilson factors, use the actual Leibniz rule. The finite integrals are well defined without a new regulator.

We detail the marked startup bound, since using the supremum of an unweighted log derivative on a failed plaquette would give no estimate. On the good set $w$ is uniformly positive near one, so the usual differentiated estimates of Equations section 3 apply at every root. A nonsmooth split is used only as the existing good or failed indicator. At a failed argument assign the incident site as in Raw section 2 and retain the entire list of tests. Expand the finitely many forces with their actual plaquette choices. Group every logarithm derivative with the **same** incident plaquette before estimating. For any one label list of size at most $p$ there is a fixed bound $p'$ on the number of such factors there, including when calculating a fixed number of derivatives. For example on the positive set one can write its marked factor as
$$
          w^{\,1-j/(2p')}\,
                   \prod_{l=1}^j
                        \big(w^{1/(2p')} D^{\alpha_l}\log w\big),
                      \qquad j\le p'.                              \tag{2}
$$
Here $D^{\alpha_l}$ is a nonempty ordered product of link derivatives. The collar lemma bounds all indicated factors on the whole group even after any other prescribed fixed number of differentiations. One can equivalently bound the numerator by $C_{p'} w^{1/2}$ directly. The splitting (2) is used **only in the estimate** after specifying the joint incidence. It changes no unmarked factor at a different plaquette and no sublist weight. Determining the incidence requires only the original plaquette reads and the attached occurrences. For disjoint inspected sets the grouping factors independently, and if several occurrences use one plaquette their supports already meet. In the coefficient expansion one can put the entire marked Taylor coefficient at that failed face, retaining all its incident source addresses. Equivalently multiply the finite nilpotent source polynomial by $w$ first and then take its coefficient. Thus the use of (2) does not assume separate copies of its weight in two factors of a connected sum.

The Wilson price $e^{-c\beta_{\rm bare} t_N^2}\le e^{-c' S_N^2}$ remains available once at a failed site. By Raw the finitely many occurrences there and at their bounded-radius neighboring stencils have only fixed powers of $\beta_{\rm bare},1/t_N,h_N$ and the order costs after taking out their label normalizations. A chain in a derivative of $D$ has its separate grouped-power gain of Start, the collar terms themselves have fixed incident radius. The numbers of assignments and the label splittings at a common plaquette are bounded by constants for the fixed list. Absorb the startup powers by the reserve as in Raw. This proves the same first-step forcing estimate for a product of marked rows as for the separate raw inputs, **including** terms with several rows on the same flag. No power of $M_{0,N}$ from a physical normalization is paid by a flag. Those powers are taken out per label before this comparison. After the first step use the regular and exceptional arrays in their original norms.

There is an additional bound useful when applying the microscopic identities. Fix a number of sites and a fixed number of prescribed plaquette positions, allowing repeats, and a product $B$ of logarithmic derivatives at these positions. At fixed period,
$$
         \int |B|\|\phi[E]\|_2\,d\nu_N\le C_{D_{\rm box},p} P_N^C    \tag{3}
$$
uniformly in their positions. Here $P_N=\exp((1+\log\log x_N)^3)$ and $B$ in this formula is for the collar only. Derivatives of the Wilson exponential after taking out the exponential give at worst additional fixed powers of $\beta_{\rm bare}$. To prove (3) use the positive upper bound $|B|\le C\prod w^{-1/2}$ with **one** factor per distinct incident plaquette, on the positive set, by the collar lemma. Use Local mass (5) for the norm. The integral is bounded by that of the product of the local centered mass polynomials and these finitely many positive gauge insertions. The latter are bounded with the fixed differentiated norms on good sets up to the costs in the delays. At failed faces replace $w$ there by $w^{1/2}$, which has the same support, bounded values and the same Wilson price by (2). Mark each factor separately. Use the total-root argument of Microscopic words section 3 with no summed microscopic positions. A constant scalar at a singleton is extracted separately. The remaining nonscalars contract after extraction, and finitely many mergers and scalar extractions cost at most $P_N^C$ by that argument. At the last fixed level apply Vacuum with the original vacuum denominator. This proves (3). It controls also the terms on a zero **fermion** vacuum, since (5) of Local mass does. This use of positivity is prior to any gauge or matter variation of the remaining observable.

## 3. Construction and the gain from each separated group

We give a more precise estimate than (1). Choose any $0<\alpha<1$ and write $\lambda_s=M_{s,N}^{-\alpha}$. Give each singleton assigned weight $\Delta_i$, taking its *raw* input to be either its usual $\mathcal D_i$ or the difference
$$
                         F_i=R_i-\mathcal D_i .
$$
For the latter choice use the constant-free version of its array after scalar extraction at each step. For the full source product use the same single-label scalar removal, then the common translation correction as below. Call an input $F_i$ a difference. For any list containing a difference, the bound in (1) on that full marked coefficient holds with $a_N^\alpha$ in place of $a_N^{1/20}$. If, on the joint test, there are $b_0$ mutually separated groups **each** containing a difference, with a fixed positive spatial margin between distinct groups, the gain can be taken as
$$
                              C\,a_N^{\alpha b_0}.                  \tag{4}
$$
One can include further groups with ordinary inputs only. Supports inside each group may meet freely. A joint test here may be supported in a product of such open regions, using the corresponding group expansion of the same product. More generally use a finite sum of such tests.

Here is the proof at fixed period, including the construction of the terms at coincidences. For one group, put $w_I=4+\sum_{i\in I}(\Delta_i-4)$ for any nonempty subset, and $m(I)=1$ if that subset has a difference, zero otherwise. For any sufficiently small $\eta>0$, the arrays with scalars extracted satisfy the bounds
$$
       C_{I,\eta} M_{0,s}^{w_I-4+\eta}\lambda_s^{m(I)}.             \tag{5}
$$
Use $M_{0,s}$ and $M_{s,N}$ also at $s=0,N$. The original singleton estimate is Columns section 5. For each difference use the proof of Equations (6), retaining $M_{s,N}^{-1+2\eta'}$ with $\eta'$ smaller than both $\eta/2$ and $(1-\alpha)/4$. The estimate includes extraction of a possible large singleton scalar **outside** the remaining array, as in (7) of Equations. For a subset of size at least two use exactly [Columns (6)](simple_columns.md#5-coincidences-and-changes-of-start): the top mixed remainder is zero. Transport down, add the simultaneous source coefficient of the nonlinear step, extract all readings through $w_I$, then solve the ordered inverse upward starting at zero at $r_I$. Use the newly computed singleton and proper subset arrays in the forcing at every level. When there is no coefficient space omit those operations. The top mixed term of the marked exponent is then the resulting $\mathcal D_N v_N(I)$, with the scalar correction described next. All these terms have support on the total input diagonal at the start.

For the growth estimate the product of costs on the parts of a partition has the required power, since $\sum (w_{I_j}-4)=w_I-4$. It includes at least one $\lambda_{s+1}$ when $m(I)=1$. The cost of moving that one weight to $s$ is $L_{s+1}^\alpha$. The zero-reading remainder with its profile Taylor estimate gains $C_{J_{s+1}}/L_{s+1}$ in the rescaled units. Thus the geometric ratio in the downward iteration tends to zero for $\eta$ sufficiently small, for example using a further $L_{s+1}^{(1-\alpha)/2}$ for all remaining small powers. The forcing in this argument may itself cost a fixed power of $L_{s+1}$ at a single step, which is bounded by $C_\varepsilon M_{0,s}^\varepsilon$ for any $\varepsilon>0$ by delay. It does not multiply at each step of the homogeneous iteration. At the top joint occurrence the estimate in section 2 supplies this forcing bound with all the label powers extracted. In the upward sum $\lambda_i\le\lambda_s$ when $i\le s$ and the ordered lift costs $C_\varepsilon M_{i,s}^{w_I-4+\varepsilon}$, with reserved $\eta$ for the summation. Induct on the number of labels assigning successively smaller losses to the parts. This proves (5), including the new scalar extracted in a joint step and the mixed column coefficients. The fixed finite levels below the reference cost only a constant.

On an even mixed scalar of nonnegative budget remove the total profile Taylor polynomial through degree $w_I$ in the short lift of Columns. Do this inside the same nilpotent exponent. Odd scalars vanish. The remainder after counting roots costs
$$
                   C M_{0,s}^{-1+\eta}\lambda_s^{m(I)}
$$
with the small losses enlarged within the initial allowance. This uses $\rho_s=b_s^2a_s$ to the power $w_I+1$, and spare cover on a failed lift. A negative even budget is at most $-1$ already. The bound sums to at most $C M_{0,N}^{-\alpha m(I)}$ since $\eta<1-\alpha$. The singleton scalar itself is removed in full. This proves the required gain in every remaining scalar with a difference.

For separated groups apply this construction within each group. No mixed top counterterm can be read across groups. Let $b(I)$ count groups in which the part of $I$ present there contains a difference. To handle absolute sums of connected arrays crossing between groups, take out
$$
                    M_{0,N}^{-\alpha b(I)}
$$
at all levels. The remaining per-root bounds within a single group are at most a fixed power of $M_{0,s}$ by (5). The extracted factors multiply favorably since $b(I)\le\sum b(I_j)$. For a joint step across groups at level $s$ above a fixed level, spend two spare cover units as in Products (10) of Columns. This gives $e^{-c M_{0,s}^{19/20}}$ at the output by the fixed margin. To spell out the induction, for a fixed mixed set use the estimates on all its proper subsets after taking out their factors. Products at the step cost at most $C M_{0,s}^{C_I}$ before this cover gain. The linear term on the same set costs at most $C_j L_{s+1}$ per root before the gain by the lowest-weight estimate, with the same two extra output units available. For sufficiently late levels
$$
            e^{-c M_{0,s}^{19/20}}
                    \big(C_j L_{s+1}+C M_{0,s}^{C_I}\big)
                                 \le e^{-(c/2)M_{0,s}^{19/20}} .
$$
Starting at zero at the top proves a bound by the last exponential for the mixed set, also for its scalar. Root sums and all the fixed earlier levels cost a constant at fixed period. This avoids trying to pay $L_{s+1}^{\alpha b(I)}$ out of a one-power linear gain at a coincident root.

At a fixed output level use the absolute marked density estimate of Positive products. The remaining finite sums for a given list are bounded by a constant times the product of its extracted factors. Retain the **same** divided vacuum bound of Vacuum on all the terms. In the exterior output, changing between any of the fixed finite-dimensional norms only changes the fixed-level constant. All lower probability draws have their usual ordered operators, bounded at these fixed levels. This proves (4) for the product before the final scalar correction, including in variation.

## 4. Correcting the scalar and comparing the products

For the full scaled list of raw and difference inputs let $K_N$ be the logarithm of the normalized source expectation after the preceding subtractions, with constant term zero. Use the convention $P_N^{\rm av}$ of Positive products (8) for the cell translation average. Add to the exponent the connected scalar
$$
                      (P_N^{\rm av}-1)K_N .
$$
Its coefficients are local on the tested labels. Indeed the nonscalar starts and joint stencil coefficients of section 3 are translation covariant, including the weighted collar forces on the full periodic lattice. Translation invariance follows after genuine evaluation of the density before numerical scalar removals. The connected identity in Positive products section 5 then says that the change is the difference of the old and the averaged numerical subtractions. The latter have total derivative budget $w_I$ in each mixed set by construction. Equivalently the bound on the change follows by averaging **already subtracted** expectations. On a separated group test the gains just proved are uniform on its translates in the averaging cell. Products and the connected logarithm preserve them by the subadditivity of $b(I)$. Re-exponentiation in the full output with the added scalar therefore preserves (4). For arbitrary smooth joint tests on compact sets the tensor-product proof extends by the Fourier test estimate in Positive products, using a higher fixed seminorm to sum the Fourier coefficients. For (4) first localize in the specified separated regions with smaller margins.

These operations are multilinear in all the input singleton starts. This is an exact assertion at a finite source order: each label occurs once, all inverse and Taylor maps are linear and fixed in advance, every term of a connected product is on a partition, and the unmarked flow and vacuum are independent of labels. Thus expanding $R_i=\mathcal D_i+F_i$ independently at each equation label, **also in all of its incident counterterms**, proves (1) by the single-group bound. With independent parameters $\theta_i$ the polynomial on $\mathcal D_i+\theta_i F_i$ has the stronger estimate (4) on each prescribed nonempty coefficient with the indicated grouping. This is an estimate of the coefficient itself and does not require extracting it by cancellation between different output addresses.

For use with physical spectators the ordinary singleton exponent for an equation label in $T_N^{\mathcal R}$ can be written $R_i+\sigma_{i,N}$ with a numerical scalar including the final correction. Since $\omega_N(R_i)=0$ by Equations (4), this scalar is exactly the singleton mean of the new prescription. By (1) it agrees up to $O(a_N^\alpha)$ with the ordinary renormalized mean. It is zero for an odd label. In particular it is bounded at each fixed period even if some intermediate scalar sums are large.

## 5. Exact rule for the variations, including a collision of equations

We give the actual finite expression to be evaluated. With $i$ a designated label and $A$ the list of all others, expand the single nilpotent exponent at $i$. Let $C_{iJ,N}^{\mathcal R}$ be its starting coefficient on $\{i\}\cup J$ for $\varnothing\ne J\subset A$, with all the field and scalar terms of sections 3–4. It has weight plus profile derivative order at most $\Delta_i+\sum_{j\in J}(\Delta_j-4)$ for a nonempty mixed term. For the expectation on a smooth product, with the tests understood,
$$
 \begin{split}
        \omega_N(T_N^{\mathcal R}(i,A))={}&
          \omega_N\!\left(\delta_f^{V_{i,N}}
                                      [T_N^{\mathcal R}(A)]\right)
           +\sigma_{i,N}\,\omega_N(T_N^{\mathcal R}(A))\\
        &+\sum_{\varnothing\ne J\subset A}\pm\,
             \omega_N\!\left(C_{iJ,N}^{\mathcal R}
                                      T_N^{\mathcal R}(A\setminus J)\right).
 \end{split}                                                       \tag{6}
$$
This is exact, with no remainder, by Equations (3). It applies to each $i$ separately with the corresponding order change, **even when $A$ contains other raw equations**. The contact products here are in the starting algebra, with no second independent prescription or vacuum denominator inserted. Test derivatives in $C_{iJ,N}^{\mathcal R}$ act on the full joint profile. Include source-order signs as in (7) of Normalized Ward equation. A separated $W$ can be included on the right inside the first variation and multiplied on the other terms. Omitting its variation costs $O(a_N^{-C}e^{-c\delta/a_N})$ by (3) above and the support reduction of Microscopic words (11). Variation on links incident to a discontinuous measurement would require an extra definition and estimate.

For clarity the following are the instructions for expanding (6) to arbitrary fixed order.

1. Keep the differentiated coefficient of every nonempty subset in the remaining starting exponential. For example, with a single other label $j$ the other singleton is $R_j+\sigma_{j,N}$, and $C_{ij,N}^{\mathcal R}$ is separately present. A link derivative from $i$ on the gauge-force part of $R_j$ differentiates $R_b\log W_g$ to $R_aR_b\log W_g$ in that order. It also hits transports, $K$, $\dot D$, $B$ and all their trace terms. Use (2) above at shared plaquettes. There is no product of individually divided variations at a zero of $W_g$.
2. The odd derivative is a left derivative of the actual ordered polynomials. For homogeneous factors $Y,Z$ and skew $B$ the second derivative has the term
$$
  \tfrac12 B_{ab}\partial_a\partial_b(YZ)
     =(\tfrac12 B_{ab}\partial_a\partial_b Y)Z
         +(-1)^{|Y|}B_{ab}(\partial_aY)(\partial_b Z)
         +Y(\tfrac12 B_{ab}\partial_a\partial_b Z).
$$
In particular either deletion can land on a term produced by an earlier differentiation. This is the operation (8) of Centered BV read on a gauge antifield. An equation with an internal stencil has also the mixed stencil term in Equations (3). The numerical corrections have zero field derivative, but their products with differentiated insertions are retained.
3. To remove remaining **undifferentiated** raw rows, first expand a term over partitions of its still present source set. Move a selected raw singleton to the first position with its graded sign. Apply (3) of Equations to the entire remaining term, including contact polynomials produced earlier. Repeat on a surviving undifferentiated singleton. Each operation removes at least that singleton. A derivative of another row is a new explicit coefficient, not an undifferentiated copy to which that original equation is applied again. If a derivative is on only one factor of a row retain the whole Leibniz expansion with its common address. The procedure terminates in at most the initial number of raw equation labels. The collar lemma justifies all these integrations by parts before any cutoff limit, including the mixed derivatives. Independent variable names on identical test profiles prevent a factorial ambiguity.
4. Equivalently one can stop after any use of (6). At the level of the expectation, different orders of these exact eliminations give the same answer, since each operation is an identity. Before integration one must retain the Lie term of (6) of Centered BV for the frame commutator. The elementary commutator is a linear combination of first derivatives with the **actual** structure constants, even if the two inserted profiles coincide.

By (1) the entire right side of (6) has the limiting renormalized correlation on the left. In particular one can evaluate several Ward identities with the same scalar convention, without assuming joint regularity of the separate forces. Equation (4) is for the **subtracted difference inputs**. It does not bound each addend of a differentiated counterterm after its parent has been split. In BV terms this supplies products of equation insertions, including the full second derivative, for the indicated physical null labels. A general rigidity defect whose one-label readings have not been removed, or independent singular measurements varying through the sites of the equation, are outside this identification.

## 6. A useful version with zero target

The proof of (5) used only the weighted startup, the single-occurrence bound with $M_{s,N}^{-1+\eta}$, and the scalar extraction for a singleton. In particular we may include the following extra independently named labels of weight $9/2$, with target zero:

* the normalized remainder of the fitted $-1$ equation with the exact stencil subtracted,
* either normalized individual $+1$ equation, and the separate $-3$ equation where present,
* for each of the six contributions in Current, its $-1$ component **minus its own transported reading field**, divided by the same $c_N$ as in (2) of Normalized Ward equation.

Indeed for the first and last use Current (5) and $1/c_N\le C_\eta M^{1/2+\eta}$. For $+1$ use (4)–(6) of Normalized Ward equation. The remaining term from the constant reading has cost $C_\eta M^{-3/2+2\eta}R_s^{1/2+\eta}$ and is bounded by $C_\eta M_{0,s}^{1/2+2\eta}R_s^{-1+3\eta}$ since $R_s\le M$. The distinct $-3$ component has no reading. These inputs are odd, so their singleton scalar vanishes. Their first-step bounds, after taking out the assigned powers, hold by Current with the chain and joint collar estimates in section 2. Reflection supplies their opposite-spin partners. The contact budgets are those of section 3 with the charge and inversion tests of Current (9) applied to the actual components.

Thus with the freshly computed, source-by-source joint counterterms, (4) holds for every coefficient containing these labels, including several repeated occurrences at the same positions. For the gauge-force and other nonlinear contributions the subtraction of the stated individual reading field matters. No bound on the same statement *without* those subtractions, or on an earlier scheme of different separately marked observables, is implied by this result.

## 7. Finite check

[The exact check](check_equation_products.py) takes the mixed spin block of Words with $c=u/\sqrt{1+u^2}$, $s=1/\sqrt{1+u^2}$, $-1\le u\le1$, and polynomial weight $(1-u^4)^{12}$. Its empty coefficient is zero at $u=0$, where the four-slot coefficient is nonzero. The gauge-direction test uses the ordinary derivative in $u$. The endpoint zeros suffice for all the repeated integrations tested here. Expand the occupied coefficients directly and integrate powers of $u$ by exact fractions. The code checks three and four colliding equation factors, each of the four terms on the second right side of Equations (3), and the cross term with derivatives on different factors. This is a finite test of the differential and its signs. It does not test the multiscale estimates. The [centered BV checks](check_centered_bv.py) separately include a noncommuting frame and independent algebraic spinors.
