# Local equation contacts at all polynomial weights

## 1. Statement and conventions

Assume the increasing-schedule construction in [Equations](simple_equations.md), [Equation products](equation_products.md) and [Positive products](simple_positive.md), and use their parent revision. We extend to simple color the calculation of [Rows](../overlap_full_action_rows_dec26.md), [Projection](../overlap_full_action_projection_dec26.md), [Averaging](../overlap_full_action_averaging_dec26.md), [Contacts](../overlap_full_action_contacts_dec26.md) and [Orders](../overlap_full_action_orders_dec26.md). The simple-group input here is the equality of the separated null dimension with its free value and the construction of **all** those null directions by equations on the actual fitted history. No vacuum energy condition is required.

Use $T_N$ of [Columns section 5](simple_columns.md) with the common scalar prescription of Positive products (8), and $T$ for its iterated limit. Include all profile derivatives as separate coordinates, acting on their own argument before any restriction. A field in a weight list has a top $\Delta$, an upper bound on its weight including those derivatives. Use a fixed nested sequence of representatives $U_\Delta$ of the centered classes $\mathcal Q_\Delta$ as in [Flux](simple_flux.md). Thus an old projection is kept at each larger top, and extra basis vectors are added. This is possible since the null criterion is identical on a sublist. Pass between any needed references at a common fixed level by the finite triangular maps in Columns. Use actual means for the centered fields in the finite approximations, and express a centered insertion in a product by linear substitution on that slot. An independent integrated identity has no further incident term.

Take a distinguished **centered separated null** $V$ with label 0 and any ordered list $I$ of physical fields, including other nulls. Test on a smooth compact joint profile $\Phi$. For $A=\{0\}\cup J$, $J\subset I$, put
$$
      w_A=4+\sum_{i\in A}(\Delta_i-4),\qquad
      g_\beta(x)=
      \left.\partial_u^\beta\Phi(x,(x+u_j)_{j\in J},\ldots)\right|_{u=0}.
$$
The dots keep all outside variables. Write $w_0^{\rm min}=3$ in even parity and $7/2$ in odd parity. Then, as insertions beside every admitted separated exterior,
$$
 \begin{split}
     T(V,F_I)(\Phi)
        &=\sum_{\varnothing\ne J\subset I}\epsilon(J,I\setminus J)
                                  T(C_A,F_{I\setminus J})(\Phi),\\
       C_A(\Phi)&=
          \sum_{|\beta|\le w_A-w_0^{\rm min}}
                           O(c_{A,\beta};g_\beta)
            +\sum_{|\beta|\le w_A} n_{A,\beta}\int g_\beta(x)\,d^4x ,
             \qquad c_{A,\beta}\in U_{w_A-|\beta|}.                  \tag{1}
 \end{split}
$$
The first sum in the second line uses centered fields. The numerical sum is absent in odd parity. The product on the right is the **completed** product with the unconsumed labels. A numerical term is integrated before the remaining product is evaluated. The sign is the Koszul sign of bringing the positions in $J$ just after 0 in their original order. The coefficients are independent of the exterior, multilinear on the stated lists, and unique for the choices of complement and normal coordinates. They exist on the full smooth test space, not just on tensor powers of one test.

An exterior can be any fixed product, with internal coincidences, separated by a positive distance from every active projection of the support of $\Phi$. We also allow fixed bounded measurements in the joint class of Positive products with their prescribed read buffers, at positive distance of the enlarged reads from all active points. This last use requires the margins in Equations and Rows. We never differentiate a Borel read of a link on the varied support. All statements concern fixed lists, first at a fixed selected period after its own onset, then increasing period. No uniform summability over polynomial order is asserted.

## 2. One block with a small remainder

We record the estimates needed to repeat a projection on a growing incident set. At cutoff $N$ write $M=M_{0,N}$, $R_s=M_{s,N}$ and $H_s=M_{0,s}$. An admissible raw mark on $A$ is one microscopic occurrence with all its addresses and a joint test norm as in Columns, periodic lifts with the original signs, and the regular and exceptional derivative and exponential cover bounds used for a single input. Suppose its cost per root is at most
$$
              C_\epsilon K M^{b-4+\epsilon},\qquad b=w_A ,           \tag{2}
$$
for every $\epsilon>0$, $K\ge1$. A scalar at the occurrence with the same bound can be included. We keep additional scalar terms already on the diagonal separately. All coefficient choices below are common for the translated frames. An arbitrary small fixed positive loss in a power can be redistributed over the finitely many operations.

**Small-mark estimate.** Suppose that after single propagation the remaining arrays and the extracted scalar before subtraction satisfy
$$
       C_\epsilon K H_s^{b-4+\epsilon} R_s^{-\gamma}
                            \qquad (0<\gamma<1).                   \tag{3}
$$
A bound with every $\gamma<1$ is available in our use. Give this mark a single new source with parity of $A$. Multiply with the ordinary starting exponent $e^S$ on unused labels and recompute the incident subtractions as in Equation products section 3. There are corrections $H_{A\cup B,N}^{\rm ct}$ on the full diagonal for $B$ a subset of unused labels, including $B=\varnothing$. With source signs understood,
$$
      \left(G_N+\sum_B H_{A\cup B,N}^{\rm ct}\right)e^S               \tag{4}
$$
has divided coefficients of size at most $C_{d,A,I} K M^{-\alpha}$ for every $0<\alpha<\gamma$ at fixed period $d$; the same is true beside the allowed exterior. For empty $B$ the correction is numerical. Otherwise its field part is a single lift of cost $C_\epsilon K M^{w_{A\cup B}-4+\epsilon}$ and weight plus total profile order at most $w_{A\cup B}$. Its numerical part is an averaged mesh density of derivative order at most $w_{A\cup B}$.

Here is the proof with multiple addresses in one occurrence. Divide by $K$ first. The step with one such mark uses (3) before any join. At a join with an incident subset the new power is determined by
$$
        (b-4)+\sum_j (w_{B_j}-4)=w_{A\cup B}-4 .
$$
It is legitimate to include arbitrarily many positions in the test of the mark since the number is fixed, the derivative norm is per argument and its anchor includes their addresses. In the downward recurrence of Columns (6) after projection the ratio relative to the target power is bounded by $C_j L_{s+1}^{-1+\alpha}$, paying the additional constants out of a portion of $1-\alpha$. When the budget is below the least weight the same bound follows directly from the gap of at least one in that parity. In the upwards sum the factor from a lower $t<s$ is $R_t^{-\alpha}/R_s^{-\alpha}=M_{t,s}^{-\alpha}$ in addition to the ordinary weight powers, which pay the inverse and the arbitrarily small losses as in Equation products (5). This proves the array and scalar bounds for all subsets meeting the mark, with $b$ replaced by their new budget and exponent $\alpha$. Take a slightly larger intermediate exponent so there is a reserve for the last sums.

For a numerical term of budget $w$ subtract the Taylor polynomial through order $w$ on the short lift if $w\ge0$. Its remainder has at least $w+1$ powers of $\rho_s=b_s^2 a_s$ up to polynomial cover costs. After the site count the sum with $R_s^{-\alpha}$ is bounded by $C_d M^{-\alpha}$, since $\alpha<1$ and the losses can be made less than $1-\alpha$. With $w<0$ in even parity there is already that full power, and failed lifts use the spare cover. For $B=\varnothing$ this applies also to a mark with several addresses. It would be incorrect to discard the entire scalar on those addresses as if they formed one point. For an ordinary physical singleton the chosen whole singleton subtraction is retained.

Apply the connected-coefficient identity of Positive products (8) to this augmented source polynomial. The small marked estimates hold uniformly over translates in one reference cell. The difference between the old scalar removal and its average is a difference of already bounded physical logarithms, with one small factor in each marked term. Re-exponentiating in (4) also preserves the estimate in the auxiliary joint density, as in Equation products section 4, without translating the measurement. Every averaged numerical derivative coefficient of order $j$ per unit physical volume now costs
$$
                C_\epsilon K M^{\max(w-j,0)+\epsilon}                \tag{5}
$$
by summing the site bounds with the factor $\rho_s^j$ for its Taylor power. The same argument applies to the ordinary mixed terms in $S$. Thus on compact profiles the mesh sum of each such numerical coefficient can be replaced by the integral with error $C_{d,l} K M^{-l}$ for arbitrary prescribed $l$ by increasing the number of test derivatives. Indeed only Fourier modes at nonzero multiples of the mesh size in sites remain in the difference. This argument acts on the numerical subset first, with derivatives in remaining variables allowed, then uses the **bounded completed** products for the others. It removes a pure common derivative of a number. No derivative on a field coefficient is removed. Tensor Fourier expansion with higher fixed seminorms as in Averaging section 4 gives the same estimates for joint tests. Restoring $K$ proves (4).


## 3. Projection at raw size

Take a pending occurrence $U_N$ of cost (2) with $K=1$. It need not have a limit by itself. It admits the decomposition
$$
   U_N=\sum_\beta
         \mathcal D_N[a_{r_\beta}^4
                         \mathcal L_{N,r_\beta} c_{\beta,N}](g_\beta)
                       +\mathcal R_N+G_N,\qquad
             c_{\beta,N}\in U_{b-|\beta|}.                           \tag{6}
$$
The sum uses the field range of (1). The first term is the field part of the appropriate ordinary singleton at the bare end. The second term is a combination of the **actual** integrated equations and profile-difference identities of Equations section 3. For $K_N=1+\sum_\beta|c_{\beta,N}|$ its row coefficients on $g_\beta$ in their stencil units have cost
$$
                  C_\epsilon K_N M^{b-|\beta|-4+\epsilon}.           \tag{7}
$$
The third term obeys (3) with $K=K_N$, for every fixed $\gamma<1$. These statements precede application inside a product. The constants and units at fixed references can depend on the prescribed list.

For the proof run the joint linear recursion of Projection (5) through $b$ in $\rho_s$ units, extracting scalars separately. Denote by $z_s$ the full projected coordinates at $s$ from the remaining array at $s+1$, with initial $z_N$ from $U_N$, and by $Q_s$ the remaining array after subtracting the corresponding lift. By Columns section 2 the one-child power after projection is $L_{s+1}^{-b-1}$ and the summed factor $L_{s+1}^{3-b}$. Thus with $B_N$ the input bound,
$$
    |Q_s|+|z_s|\le C_\eta B_N M^\eta R_s^{3-b+\eta}.
$$
Use the effective coefficient $\mathsf w=z_N+\sum_{r\le j<N}\mathcal L_{N,j} z_j$ from the eligible reference $r$. Its bound is $C_\epsilon M^{b-4+\epsilon}$ by the inverse estimate in Columns. At $s$ the remaining difference has the two terms
$$
              Q_s-\mathcal D_s\sum_{r\le j<s}\mathcal L_{s,j} z_j .
$$
Indeed forward propagation of the lift restores exactly all the terms indexed at or above $s$. In the sum use
$$
       M_{j,s}^{b-4+\eta}R_j^{3-b+\eta}
                               =R_s^{3-b+\eta} M_{j,s}^{-1+2\eta}.
$$
Consequently this difference costs at most $C_\eta H_s^{b-4+3\eta}R_s^{-1+4\eta}$ up to a fixed increase of the small losses. If $b<w_0^{\rm min}$ skip the projection and use the least weight directly. The finitely many initial steps have fixed cost.

Only in the projected lift change to common and normal derivative variables. The bare stencil at $N$ for a given field coordinate is independent of the test. Rewrite each derivative as a linear combination of tangential and normal derivatives. A factor $\rho_N^{|\beta|}$ is retained in the coefficient of the actual normal derivative of order $|\beta|$. Change tangential units to $a_N$. Powers of $b_N$ cost $C_\eta M^\eta$. Thus the resulting vectors $\mathsf w_\beta$ have cost $C_\epsilon M^{b-|\beta|-4+\epsilon}$. This step changes no test value in the unprojected $U_N$.

At each $b_\beta=b-|\beta|$ resolve $a_{r_\beta}^{-4}\mathcal L_{N,r_\beta}^{-1}\mathsf w_\beta$ into $c_{\beta,N}$ in the fixed complement and $n_{\beta,N}$ in the actual finite subspace $\mathcal N_{d,N}$ of Equations. For large selected periods beyond their own onsets these are transverse with uniformly bounded projection, by convergence of the subspaces there. Each vector has at worst polynomial growth in $M$ by the step inverse estimates. One must use the following identity on the **raw** range of the effective equation columns $\mathsf w_i$:
$$
    \sum_i\alpha_i\mathsf w_i
       = a_{r_\beta}^4\mathcal L_{N,r_\beta} n_{\beta,N}
       = \mathsf w_\beta-
                    a_{r_\beta}^4\mathcal L_{N,r_\beta}c_{\beta,N}.    \tag{8}
$$
The inverse on this range is bounded by Equations (5) and its effective column estimate. Thus the right side gives (7) directly. Multiplying a bound on a unit **reference** null vector by $|n_{\beta,N}|$ could lose all the gain.

In (8) add and subtract the actual rows with these coefficients. By the estimate immediately following (5) of Equations the difference costs $C_\eta K_N H_s^{b_\beta-4+2\eta}R_s^{-1+2\eta}$ in the single profile norm. Restriction of $|\beta|$ test derivatives to the diagonal costs at most $C\rho_s^{-|\beta|}$, with further tangential derivatives measured in $a_s$ units and paid by the available joint norm. This restores (3). For the scalar extraction make one linear estimate on the remaining input at the adjacent level before dropping its scalar. The one-step powers, including the change in $R_s^{-\gamma}$, are absorbed in the allowed small loss at that level. At $N$ use (2) and (7) on the actual rows. This proves (6)–(7) including (3) with the stated exponents. The two lowest tops need no equation-space inversion.

## 4. Returning the mark to the product

Use formal sources of the same parities as their labels and make every summand of the exponent even by writing sources first. Fix signs by ordered extraction in this algebra. We state explicitly how a single pending occurrence generates only larger pending sets.

* For each field part in (6), multiplying it by the ordinary exponential on the unused positions gives the completed insertion minus all missing exponent coefficients with that field incident. The singleton numerical correction is put in the numerical term on $A$, also for the chosen centering. Every further missing term involves a nonempty subset $B$ of unused positions and is multiplied by the exponential on the rest. The order budget on $A\cup B$ is $w_{A\cup B}$ since the new field with its tangential and normal derivatives costs at most $b$. The field part is bounded by (2) there with $K=K_N$, using Columns (6)–(7) in joint units. The numerical term is on the full diagonal with the same total derivative budget. The calculation uses the actual reference of that product, which can differ from the joint reference for the previous list.
* For $G_N$ use (4) with the **whole** unused product present, retaining the negatives of all the incident corrections. Its numerical term on $A$ is kept. All other terms have the new order bound just proved. An error at this step is an estimate after evaluation. It is never put back as a microscopic occurrence.
* For $\mathcal R_N$ use the exact equation on the exponential on the unused positions. A profile-difference identity sums to zero, using the original shifts rather than continuum test derivatives. In a gluino or gauge equation use the corresponding operation $\delta$ on the right of Equations (3). With $B=\dot D C^{-1}$ and the factor $\zeta$ and stencil $\mathsf P$ there, one gets
$$
     \delta e^S=
          \left(\delta S+
              \sum_{lm}\mathsf B_{lm}
                       (\partial_l S)(\partial_m S)\right)e^S ,
       \qquad \mathsf B_{lm}=-\tfrac12\zeta\,\mathsf P B_{lm}         \tag{9}
$$
for the gauge term in the units of Equations. All row normalizations multiply this identity. For the gluino term omit the quadratic contribution. Indeed the two left deletions give $\partial_l\partial_m S-(\partial_m S)(\partial_l S)$, and $\partial_l S$ is odd. The term with one deletion in $\mathsf P$ and one in $S$ is kept in $\delta S$. Both ordered splittings of the remaining incident set occur. After removing the sign of pulling the row past the sources, the sign for an ordered pair $I_1,I_2$ in the second term is the shuffle sign times $(-1)^{p_1 p_2+p_1}$, where $p_j$ is the total parity on $I_j$. This follows by moving the two derivatives through their own sources and the second source block through the first differentiated coefficient. It is (5) of Rows, and is also the second-order contribution of [Centered BV](centered_bv.md).

In (9) a derivative of an incident stencil is local at its actual link, and a deletion is joined to the equation root by a kernel chain. The two deletions of the split term are joined by the differentiated kernel with its marked link, so the whole incident subset is **one** rooted occurrence. The exponential chains and derivative estimates of Equations section 3 pay the sums over displacement, placement, changed root and the finite powers of the joined diameter. For a direct link derivative, the one extra differentiation of a fixed microscopic matrix stencil costs at most $C^{J_N+3}(J_N+3)!$ times the fixed normalization powers by the ordered product rule on good links. This costs $C_\eta M^\eta$ by the delays of Flow. On a failure retain the supplying flag and the original test split. The supported collar force is defined by differentiation of the weight and has the estimates in Equation products section 2, including several incident factors. Real adjoint transport is isometric and every finite invariant contraction has a fixed norm. The delay and the initial exceptional reserve pay these factors as in the proof of Rows (6). In particular there is no new unrestricted lattice volume factor in the cost per root. For any one or two incident blocks $B_j$,
$$
       b-4+\sum_j (w_{B_j}-4)=w_{A\cup B}-4 .
$$
Thus every new term meets (2) with $K=K_N$ and nonempty $B$. Differentiations of a separated exterior cost $C_{d,W} M^C e^{-c/a_N}$ by Equation products (6) and Rows (7), even with the possible polynomial growth of $K_N$. The direct derivative of a read at the changed link is absent by its margin. A chain to even one exterior deleted slot supplies the exponential. In deriving this statement unused conditional draws may be integrated first. No inverse of a singular spin matrix or a sampled probability is needed.


## 5. Detection and limits

For each $A$ use a finite matrix of tests that separates all the coordinates on the right of (1) on the **total** diagonal of $A$. On $g_\beta$ use
$$
           \Phi_\beta(x,u)=\frac{u^\beta}{\beta!}\xi(u)h(x)
$$
with $\xi$ smooth, one near zero and of sufficiently small support. These are dual for all the normal Taylor orders. For an even numerical coordinate take the empty exterior and a test $h$ of integral one. For each field coordinate use a finite separating list for the centered complement as in Short distances section 4, with covariance against the exterior. Such a list also exists directly by the definition of the null space and finite dimensionality. The supports can be taken inside a fixed compact chart with exterior distance positive for the finite set, reducing the width of $\xi$ afterwards. Retain a square invertible submatrix. Consequently the finite physical test matrices $P_{d,N}$ and their inverses are bounded at large selected periods beyond their depth onsets, with an invertible limit. Indeed the entries converge by Positive products, and the limiting matrix is block diagonal by the choice of tests. This step does not require positivity of each particular complex pairing.

To initialize (1), choose $V_{d,N}\in\mathcal N_{d,N}$ tending to $V$ in the two limits. One can use orthogonal projection, after selecting convergent subspaces at fixed periods as in Equations section 4. The physical product with this centered label has the desired limit by multilinearity. By Equation products (1),(6) it may be replaced, with error $O_{d,\alpha}(M^{-\alpha})$ for any fixed $\alpha<1$, by the actual equation and all its recomputed incident terms. Center the new singleton with its own mean. Since the expectation of the bare equation is zero, the singleton numerical addition then cancels. Its action on the unused exponential is (9) with $A=\{0\}$. Together with the incident exponent terms this gives the pending blocks with at least two positions. They satisfy (2) and the stated numerical budget. This also proves the zero-exterior-contact assertion for a singleton, including in the auxiliary class. We can first leave all other positions in their ordinary uncentered coordinates. Centering them after the calculation is multilinear substitution, since an identity has no incident contact. The values multiplying each proper sublist are bounded in the two limits.

At each new set $A$ collect all its pending terms with their signs. Suppose the coefficients on proper incident subsets have been shown bounded and convergent. Then (2) holds on $A$ with bounded prefactor by section 4. Use (6) and make the three replacements in section 4. On a list with precisely the positions of $A$ there are no unused active positions in these replacements. All numerical terms give uniform-mesh diagonal terms of finite order including those from (4) and the singleton corrections. Convert to integrals as in (5), discard common derivatives of numbers and combine with the fields in (6). The vector $v_{A,d,N}$ of the coefficients so obtained includes the resulting numbers. It is initially only of polynomial size, since the raw coefficients, representative changes and scalar budgets have that property.

Let $Y_{A,d,N}$ be the column of tests just chosen on the actual product on $A$ after the **completed** terms determined on proper incident subsets have been removed. The preceding calculations give
$$
          |Y_{A,d,N}-P_{d,N} v_{A,d,N}|
             \le C_{d,A,\alpha} M^{-\alpha}(1+|v_{A,d,N}|).         \tag{10}
$$
Here $K_N$ of (7) costs at most the indicated right-hand factor. For the numerical mesh estimate take a larger fixed Fourier order than the polynomial cost. All previous errors have already been bounded after evaluation with the remaining positions present. The test column is bounded and converges by the ordinary completed products and induction. Take the onset large enough to absorb the last coefficient of $|v_{A,d,N}|$ after applying the bounded inverse. This gives a uniform bound in the iterated limits. The same relation now gives the limits of the coefficients at fixed period and then on four-space, with
$$
                 v_A=P^{-1}Y_A.                                     \tag{11}
$$
For an empty coefficient space (10) is simply a vanishing estimate.

Use the very same finite coefficients in all lists containing $A$. Returning the field, remainder and equation to the larger product was already justified in section 4 with at most the factor $K_N$, now bounded. The scalar mesh replacement may be made on the remaining **completed** product, including its overlapping tests. Thus only larger sets are left to consider. This proves the induction on the finite active list. In particular no error estimated on a smaller **expectation** was multiplied by a larger bare stencil. The construction in (10) is independent of any unused positions and works also with the auxiliary exteriors by the same finite-period bounds. The exponent $\alpha<1$ refers to the estimates with finite projections and finite detected coefficients, and assigns no rate of convergence to (11).

Equation (1) follows on passing to the limits. Uniqueness follows by repeating the separating tests, starting with the smallest set on which two rules disagree. Only tests with separated physical exteriors are needed for this uniqueness, even when comparing consequences for the admissible measured exteriors.

## 6. Multiple reductions

For a prescribed list of disjoint blocks give each a positive integer multiplicity equal to the number of original positions it represents. A singleton initially has multiplicity one. To merge a set use its weighted common position $y$ with weights $m_i/m_A$, $m_A=\sum_{i\in A}m_i$. Its tangential derivative is $D_A=\sum_{i\in A}\partial_{x_i}$, and the internal derivatives are generated by
$$
                d_i^A=\partial_{x_i}-(m_i/m_A)D_A,\qquad
                              \sum_{i\in A}d_i^A=0.                 \tag{12}
$$
Omit a redundant direction per coordinate. Changing from (1) to these coordinates uses only linear substitutions and tangential derivatives of the output, preserving total order. For a tangent derivative of a field use its actual profile-derivative coordinate. If it has a null part use (1) on that part before larger restrictions. A tangent derivative of a number integrates to zero. This is the triangular re-expansion of Orders section 1. For a new family of blocks the derivatives internal to the individual blocks, together with those between their centers, form a basis for all the normal derivatives of their union. This follows by recovering each $\partial_{x_i}$ from (12) and the common derivative at the next level. The change preserves the filtration by total order. In particular one cannot replace the multiplicities by one after each collapse.

For several null inputs apply (1) first at any one of them and continue on the remaining null slots. Every contraction consumes an incident slot. Ordered shuffles retain their Koszul signs, and a numerical output is integrated independently. For the final one-block terms, two elimination orders agree coefficient by coefficient. One way to see this is to organize all outputs by partitions of the original set as in Orders sections 2–4. For each final block containing nulls, the first null chosen within it contracts a subset containing that null. Further contractions leading to that same final block only involve its original positions. Terms on distinct blocks acquire just the sign of bringing the blocks into final order, by supercommutation of disjoint operations. Hence the coefficient for a given partition is the signed tensor product of the one-block coefficients with the induced orders. A singleton with a null and no incident slot contributes zero. By induction on the number of positions, all proper partitions therefore agree for two orders. The remaining difference is on the total diagonal, of bounded degree by additivity of $w_B-4$ under merger, with all normal derivatives as in (12). It is zero by the separating tests. The argument includes a numerical final block. Thus the resulting identities hold simultaneously, without an assumption of pairwise-only contacts.

These are relations for **equation insertions**. They do not identify a fixed non-null bare field with its renormalized representative. They also do not justify applying a current plateau in place of a local divergence test at its differentiated contact.

[Finite checks](check_simple_contacts.py) test the normal-order conversion, power losses and simultaneous triangular detection. See also [the integrated equation test](check_equation_products.py) for the two deletion orders.
