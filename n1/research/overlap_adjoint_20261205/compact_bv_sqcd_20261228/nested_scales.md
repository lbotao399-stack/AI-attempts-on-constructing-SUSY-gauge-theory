# Local expansion with unequal internal distances

## 1. Estimate and use

The next issue for [mixed fields](mixed_fields.md) is the **Euclidean** contact problem. We need to replace a small cluster by local fields while other distances, both inside and outside, may be much smaller than its diameter. A bound for a compact set of shapes of pairwise different points does not immediately suffice. Here is a version with a cost for each point and a power of the exterior gap **linear in the expansion order**. This detail allows high-order approximations whose absolute costs use a fixed power of the resolution.

We work under the hypotheses of [Connected groups](connected_groups.md), with the pre-ratio and delay choices of [Sparse insertions](simple_sparse.md), [Generation](simple_generation.md), and of [Expansion](../overlap_schedule_expansion_dec27.md) and [Expansion operators](../overlap_schedule_expansion_operators_dec27.md) at the parent revision of [Start](simple_start.md). We use those two proofs for the clump, tuning and column estimates. The changes and the bounds on the exponents are detailed below. This is conditional on the same absolute integration estimates with spare cover units. Write $S$ for a separated Euclidean function. We can use the untwisted vacuum or any of the central sector forms in (5) of Connected groups, with uniformly bounded multipliers there.

Use the following graded space $V$ of local fields. In each simple factor take the separated physical quotient, with the unit and a nested basis through each top. Use the physical Maxwell Wick fields modulo separated nulls in the free factor. Use the tensor product of these spaces in factor order, with additive tops. This choice uses exactly one local field per factor in a mixed vertex. All weights and upper bounds on weights belong to $\tfrac12\mathbb Z_{\ge0}$. We take invariant norms on each finite list for the compact Euclidean spin action and reflection, using a basis adapted to the filtration. The untwisted product separates this list, as explained below.

For a word $A$ of $k$ specified fields at distinct points $x_i$ within $r$ of $z$, write
$$
 \begin{split}
       d_i(A)&=\min\big(1,\min_{j\ne i}|x_i-x_j|\big),\\
       N_r(A)&=\prod_i \min(r,d_i(A))^{-w_i-1},\\
       N(W;K)&=\prod_{j\in W}\min(d_j(W),\operatorname{dist}(y_j,K))^{-w_j-1}.
                                                                  \tag{1}
 \end{split}
$$
Here $w_i$ is the top of the basis label, $W$ is an exterior word at points $y_j$, and a minimum over the empty set is infinity. Empty products have cost one. Unit insertions can be dropped. Use total variation with these costs for sums or integrals, expanding in the chosen bases. The constant one in the exponents is slack. For any fixed positive slack the proof works by tightening the small exponents. Put $H=\min(1,\min_{j\in W}|y_j-z|)$.

**Result.** For each half-integral $b\ge4$ there is a linear map $\pi_b^z$ to local fields at $z$ of top at most $b$, exact on those fields. It uses finitely many fixed measurements in the untwisted system, possibly averaged over a compact group. It is independent of $r,W$ and of the multiplier, and covariant under translations, spin rotations, reflection and graded permutations of the input. For small $r$ and $H\ge r^{1/7}$,
$$
 \begin{split}
    |(\pi_b^z A)_u|&\le C\, r^{u-1/8} N_r(A)
                                                  &&(u\le b),\\
    |S((A-\pi_b^z A)W)|&\le C\,r^{b+1/4}
              H^{-C_0(b+k+1)} N_r(A)\,N(W;\{z\}).                \tag{2}
 \end{split}
$$
The constants can depend on the finite field lists and their numbers and $b$. **$C_0$ does not depend on $b$, any field weight or the number of exterior insertions.** It may depend on the fixed number of gauge factors. No bound on their engineering dimensions is needed in advance. For $r$ bounded below by any positive constant the estimates with fixed measurement supports are only used where the supports stay disjoint. For $r\to0$ all those supports lie outside the cluster. We allow ordered lists in (2), with the sign for putting the cluster first.

Here are two elementary estimates. The point forms and rotation law of [Local relativistic fields](simple_wightman.md), [Vacuum multipliers](vacuum_multipliers.md) section 2 and Mixed fields give for any $\eta>0$
$$
       |\partial^\alpha S(A)|
             \le C_{\alpha,\eta}\prod_i d_i(A)^{-w_i-\eta-|\alpha_i|}.
                                                                  \tag{3}
$$
Indeed on any fixed number of points one may choose a direction with projection of every pair difference of magnitude at least $c$ times its length. The excluded strips on the unit sphere have total measure $O_k(c)$. Rotate and use time order. Every field then has heat at least $c'd_i$ available on both sides, with any extra end heat on a stationary vector. A derivative can be counted in its label, or paid for from adjacent gaps. The multipliers commute with these heats. The argument is uniform on the whole space, including at large separations. If a product $A W$ is separated across the two sets by at least $s\le1$, (3) gives $C N_s(A)N(W;\{x_i:i\in A\})$, also allowing a smaller cutoff $s$ on $W$.

The untwisted simple quotient through $b$ is separated by finitely many words $W_j$ of compact smooth smears a fixed distance from the origin. Indeed the functionals $V\mapsto S(V(0)W_j)$ separate by translation, testing and the definition of the quotient. They span the dual in finite dimension. They can be chosen in a small fixed ball away from zero if necessary, by real analyticity at separated points and continuation in the connected configuration space. The same assertion applies to Maxwell by its definition. Choose products of these measurements, with disjoint small regions in the different factors, and restrict to the basis of total top at most $b$. Include a test for the unit. Thus there are linear coordinates from exterior words which on $V_{\le b}$ give exactly its components. Apply these coordinates to $A$ beside those words translated by $z$, using the **untwisted** function, and return the local combination at $z$. Average the map equivariantly over the compact spin group and the reversing reflection if desired, using the antilinear conjugation on both sides for the latter. This defines $\pi_b^z$. For a graded input use the order reversal with its Koszul sign. These tests can also be made with points instead of smooth smears, since the separated functions are smooth. The proof of (2) will first make other choices of coefficients, then pass to this projection.

## 2. Marks at individual scales

We give the interacting proof for a single simply connected factor first. Write $M_s=M_{0,s}=a_0/a_s$, $L=L_{s+1}$, $\epsilon=1/100$. Take a large interior $q=q(r)$ as in Expansion (5)–(7),
$$
       r\le a_q\le r\,\Xi_q^{1/\sqrt{\lambda_q}},\qquad
       \lambda_q=1+\log\log x_q,\qquad \Xi_q=\exp(\lambda_q^7).
                                                                  \tag{4}
$$
All fixed powers of $\Xi_q$ are subpowers of $1/r$. Insertions are evaluated first in the original reference coordinates. Take disjoint smooth bumps, integral one, centered at the positions, each of the form $\sigma_i^{-4}f_i((x-x_i)/\sigma_i)$ with
$$
  D_i=\min(r,d_i(A)),\qquad
  \sigma_i=c_* D_i^{1+\alpha},\qquad
  \text{amplitude } D_i^{w_i+\eta},\qquad 0<\eta<1 .               \tag{5}
$$
Here $c_*$ is a small fixed constant and $\alpha>0$ is sufficiently small for the fixed list, for example less than $\eta/(1000(\max w_i+10))$. Smooth shapes are in bounded sets with bounded support. More vanishing moments can be imposed without changing the powers. Use centered fields. The uncentered case is a finite expansion including shorter lists. For a field of lower top in such an expansion one can retain its old $D_i$ and normalization if desired.

**Array bound.** With any fixed spare output cover reserve needed in merging, the total norms of all the nonempty subsets at $q$ and the absolute sums of their extracted numbers in Expansion (10) are bounded by $\Xi_q^C$, uniformly as individual $D_i$ decrease. At $s\ge q$, weighting all marks of this cluster by $M_{q,s}^{-C_3}$ per mark bounds the corresponding one-cluster arrays by $\Xi_q^C M_{q,s}^{-1/2}$ with fixed $C_3$. The statement is for the fixed $k$ variables of one cluster. In a sum over clusters it is a bound **per cluster**, before use of the cover across distinct clusters.

Here is a proof making explicit the change from a common separation in Expansion Lemma 1. Use the numerical recursion of Sparse insertions (4)–(6), including the linear **total** norm factor $C_j L^{-3}$. Put $q_i$ first with $M_{q_i}\ge\sigma_i^{-1-\alpha}$. For all large $q$,
$$
    q_i\ge q,\qquad
   \sigma_i^{-1-\alpha}\le M_{q_i}\le C_\alpha\sigma_i^{-1-2\alpha},
     \qquad M_{q_i}\sigma_i\le C_\alpha M_{q_i}^{2\alpha}.           \tag{6}
$$
Use normalized amplitudes (5) throughout. Treat a label at $s>q_i$ temporarily with the additional weight $M_s^{-A_0}$, $A_0>2\max w_i+20$, and remove that extra weight at and below $q_i$. Its singleton at $s\ge q_i$ before the extra weight has supremum norm at most
$$
          C D_i^{w_i+\eta}\sigma_i^{-4} M_s^{w_i-4+\alpha}.
                                                                  \tag{7}
$$
This is the one-label estimate of Sparse insertions section 3, since $b_s^2a_s\le C\sigma_i$ at these levels. Profile derivatives of order $l$ cost $\sigma_i^{-l}$ with column weight $w_i-l$. To sum over roots at cover $n$ costs at most $C(1+M_s\sigma_i+(1+n)b_s)^4$. A spare unit pays the powers of $n$. The weighted total above $q_i$ is thus at most $C M_s^{-5}$, using $M_s\sigma_i\ge1$ and the subpower costs. At $q_i$, use (6) in (7) with the root count. The **unweighted** total is at most $C M_{q_i}^{-\eta/2}$. For example $D_i\le C M_{q_i}^{-1/((1+\alpha)(1+2\alpha))}$, so the loss from the power $w_i+\eta$ and all the additional powers $O(\alpha)$ is less than $\eta/2$.

For a set containing at least two labels, if any of them has $s\ge q_i$, its cover is at least
$$
                 c D_i M_s/b_s\ge c' M_s^{\alpha/2} .             \tag{8}
$$
This estimate uses just the trip to another support from this particular support. Thus both the temporary weights and the entire loss in changing them at those steps are paid for by one spare cover exponent. More precisely use the incoming weighted norm, apply the step with (6) of Sparse insertions, then charge at most $M_{s+1}^{A_0 k}$ and the polynomial root count to (8). There is still an $\exp(-c''M_s^{\alpha/2})$ gain after decreasing $c''$. This applies to the new numbers too. It is important to use it **at** the step removing a weight, where (7) alone applies only to the singleton.

For the other sets every $s<q_i$ involved and all incoming marks for them have their final weight. Let $t_s$ bound the sum of total norms for this cluster with the weights just specified. For such sets the count of output roots with a designated label is at most $C_\alpha M_s^{12\alpha}$ after one cover sum, by (6) and subpower bounds. The linear term does not need this count. Therefore their contribution to the total and to new numbers, apart from the suppressed sets above, is bounded by
$$
       C_j L^{-3} t_{s+1}
             + C_\alpha M_s^{12\alpha} p_s t_{s+1}^2 .              \tag{9}
$$
For large $q$ downward induction gives $t_s\le M_s^{-\eta/4}$ at all $s\ge q$. Indeed the linear coefficient is eventually at most $L^{-2}$, and the nonlinear term, the at most $k$ new singletons and the bound from (8) use less than the remaining margin. Here $p_s$ is subpower as in Sparse insertions. Enlarging the fixed starting constants accommodates each required top and cover reserve. Start beyond all the $q_i$ at fixed positions and then remove the ultraviolet cutoff. There is no bare coincident entry at these separations. The estimates sum the multi-label scalar extractions over $s\ge q$. The singleton numbers at $q$ cancel the extractions **below** $q$ and are bounded by the linear total norm estimate there. If using actual centering, the additional scalar is a one-label expectation in the old convention, bounded by Sparse insertions (15) with one label and $b=0$ there. One can instead expand the centering after the estimate. The finitely many early ratios in this linear bound merely give a constant.

Finally replace the temporary weights at $s\ge q$ by the common $M_{q,s}^{-C_3}$. Their ratio for a label with $s>q_i$ is $M_q^{A_0} M_{q,s}^{A_0-C_3}$. Since $M_{q_i}\ge c M_q^{1+\alpha}$ by (4)–(6), $C_3$ can be fixed so that this is at most $C M_{q,s}^{-1}$ everywhere needed. For the other labels there is no loss. This proves the array bound. In particular it is uniform without assuming $D_i\ge r^P$ for any $P$.


## 3. The one-cluster subtraction

Write $b'$ for the largest weight at most $b$ of the given parity. Thus $b'\ge b-1/2$. We use $\theta=b'+1-\epsilon$ for the residual. Everything in sections 3–4 concerns the normalized smooth product (5), so no factor $N_r$ is needed there. One can take shapes with signs. Denote this product by $A_f$ and take $o\in\Lambda_q$ within $O(a_q)$ of $z$. Use a fixed smooth profile $\psi$ of integral one and vanishing moments through $4(\lceil b\rceil+2)$, writing $\psi^{q,z}(x)=a_q^{-4}\psi((x-z)/a_q)$. Such a profile is obtained, for example, by adding derivatives of a bump successively to cancel the moments. The displacement in the chart of $o$ ranges in a compact set.

Merge at $q$ using Expansion (9)–(13). For clarity the centered scalar numbers of a multi-mark sublist are the sums of its scalars from levels $s\ge q$, and those of a singleton include the negative scalars of levels $s<q$. Put $\eta_S=\prod_{i\in S}\eta_i$ in fixed order. The regular coefficient on $S$ is the sum over signed partitions of the products of the corresponding regular entries plus their numbers. For the exceptional packing keep the terms with disjoint flagged supports for sublists of $S$, and add one term of the regular partition sum on the remaining labels. Take $o$ and the regular supports as the core. Other exceptional entries that meet this core can have to join the same connected component. **First** test disjointness of the original exceptional entries, **then** form the connected components on the enlarged supports. Equivalently use the nilpotent $\tau_c$ of Expansion Lemma 2, with one merged variable $\zeta_c=\eta_c$ on the full list and variables $\tau_c\eta_S$ on its nonempty proper subsets. The last linear evaluation sends either power zero or one of $\tau_c$ to one. This counts each original packing once, since its inner marked entries and its remaining regular partition determine the clump uniquely.

The bound (12) there follows from section 2 since all the marks are within $C a_q$ of $o$, adding $o$ to the cover costs a bounded number of balls, and the old roots are summed. Products use the same absolute coefficient bounds. Hits of the unmarked exceptional entries cost $C\exp(-c S_q^2)$ per site of the core, which has at most $C(2b_q+1)^4 n$ sites at cover $n$. A spare unit pays this sum. These arguments use no lower bound on internal distances at the merger. Below $q$, a set from this cluster alone carries just one of the merged variables and evolves by the linear map $T_s$ of Generation (4). In particular the **full** coefficient has no nonlinear forcing. An unmerged $\eta_i$ below $q$ belongs to a term meeting another group.

Subtract one local mark through $b'$ with test $\psi^{q,z}$, and add a number to cancel the entire scalar of $\zeta_c$ in the exponent. The tuning of Generation section 2 and Expansion Lemma 3 gives, for the resulting coefficient and the proper-subset coefficients,
$$
    |\widehat G_s(c)|\le \Xi_q^C M_{s,q}^{-\theta},\qquad
    |\widehat G_s(S)|\le \Xi_q^C M_{s,q}^{-29/10}
            \quad(\varnothing\ne S\subsetneq c,\ s\le q).           \tag{10}
$$
Indeed the one-label map on the readings through $b'$ has inverse norm at most $\Xi_q^C$ in thin coordinates. The profile moments form a triangular matrix with diagonal one, still with bounded inverse at all the displacements just used. In the window of Generation (3), the lower bound on the map for unit input is $P_q^{-C}R^{-b'}$ by the single-label comparison (6) there, exactly as in Expansion Lemma 3. Equation (5) of Generation applies with zero forcing to the difference. No free approximation to a product with close internal points is used in this step. The proper subsets use the lowest linear decay. The number just chosen is bounded by $\Xi_q^C$ by section 2 and the summable linear estimates for scalar extraction below $q$.

In physical coordinates the subtraction has a vector $D^z=a_q^4 I_q d$ and a scalar, with $|d|\le\Xi_q^C$. Here $I_q$ includes any fixed reference changes of [Short distances (2)](simple_short_distance.md). The filtration bound is
$$
                        |D^z_u|\le C_\delta r^{u-\delta}
                             \quad(\delta>0).                       \tag{11}
$$
In fact a component of $I_q d$ with field weight $v$ and profile derivative of order $j$ costs $C_\delta M_q^{4-v-j+\delta}|d|$ by the one-label triangular bounds of [Symmetry Lemma 3](../overlap_schedule_symmetry_dec26.md) used in Expansion (20). Those estimates use just the inverse reading matrices, the profile dilation by $a_q$ and the subpower losses of [Local columns](simple_columns.md). In removing separated nulls use the filtration-preserving projection of Expansion section 6, obtained by keeping independent classes in order of increasing weight. Lowering a weight preserves (11). We use actual centered local fields plus the unit in the smooth subtraction. One may initially use the scalar prescription before centering as in Expansion. The possible additional number times the unit is bounded by $\Xi_q^C$ up to $M_q^\delta$ for any $\delta>0$, by the single-label estimate and (11), or by taking the mean in the estimate below.

## 4. A power count for the slab

We record the details needed from the column argument. For $c r^{1/7}\le t\le1$, with any fixed $c>0$, work first at $t=1/(4m)$, $m$ a large integer, $\varepsilon=t/2$. Set $l_0$ first with $M_{l_0}\ge C_1\varepsilon^{-2}$. Then
$$
 C_1\varepsilon^{-2}\le M_{l_0}\le C_2\varepsilon^{-3},
                               \qquad M_q\ge\varepsilon^{-4}.       \tag{12}
$$
The conclusions are unchanged when $t$ is bounded below, by using a smaller fixed gap. We use **cost** in the precise sense of Expansion operators sections 2–4, in which a product in a cell at separations and margins of order $\varepsilon$ is bounded by a fixed constant times the product of its costs, via a reflected filling with the same labels. Terms can be added with absolute coefficients when their expansions hold against all the other allowed factors. Only the constants, not the powers of $\varepsilon$ given below, may depend on the particular finite weight lists.

A residual tuned at the actual place $z$ has cost at most
$$
       C\,\Xi_q^{C}\,
       \varepsilon^{-30k-3(b'+1)} M_q^{-\theta+\epsilon/2}.           \tag{13}
$$
This is Expansion operators (12). We spell out why its proof works for (5). In a filled period above $l_0$, distinct groups have separation at least a constant times $\varepsilon$. A set meeting $m'\ge2$ groups has cover at least $2c_0(m'-1)M_s^{9/20}$ at level $s$, and at cover $n$ the number of groups read near a root is at most $C(1+n)^4$. At and above $q$ take the common extra weights $\rho M_{q,s}^{-C_3}$ of section 2 with $\rho=\Xi_q^{-C'}$. Thus the one-group bounds in the proof of Expansion operators (11) hold even with the unequal separations. Below $q$ use
$$
      \rho^k M_{s,q}^{\theta-\epsilon/2}\ \ (\zeta_c),\qquad
      \rho^{|S|}\ \ (\tau_c\eta_S),\qquad
      \rho M_q^\theta\ \ (\eta_i\ \text{in outer terms}).           \tag{14}
$$
Equation (10) controls the one-group terms. When choosing the constants, the subpower bounds of Generation section 2 and Expansion operators section 2 on the step costs $p_s$ apply down to $l_0$. We use that above $q$, $p_s\le P_q M_{q,s}^{1/4}$ and below it $p_s\le C P_q$ for the fixed lists, with a fixed power of $P_q$ also harmless. Thus $\rho$ can make the weighted sums times $p_s$ uniformly small.

A change of weight in a step for several groups costs at most $L^{C m'}$, except at a merger where it is at most $M_s^{C m'}$. The exponential cover gain pays both, including the connected collection of clumps and external exceptional terms in the merger, by the same hit bound at the core. The upper bound on several-group terms is then $\exp(-c_0 M_s^{9/20}/2)$ as in Expansion operators (11), by the linear plus geometric estimate with one spare cover unit. The induction here uses the sum over sets within the supremum over roots. Below $l_0$ freeze weights and give each variable the additional factor $\lambda=M_{l_0}^{-10}$. The supremum norm across nonempty sets is at most $M_{s,l_0}^2\lambda\le M_{l_0}^{-8}$ as in [Operators (14)–(15)](../overlap_schedule_operators_dec26.md). The scalar of $\zeta_c$ cancels in total. The proper-subset numbers sum with their weights to a bounded amount per cluster. Other terms use the cover gain above $l_0$ and the small norm below it, giving at most the volume times a constant. The vacuum division uses [Vacuum (4)](simple_vacuum.md).

For the top coefficient after evaluation in $\tau_c$, a cluster contributes $\zeta_c$, or $\tau_c\eta_S$ together with all remaining individual variables, or all individual variables. The weight in every case is at least $(\lambda\rho)^k M_{l_0,q}^{\theta-\epsilon/2}$. There are at most $2^k$ possibilities. This proves (13) including its powers, on taking the root in the chessboard inequality of [Positive products](simple_positive.md). The norm bound has to be applied to the **difference** with its tuned mark in the same exponent. Taking absolute values of the two untuned correlations here would lose the power of $M_q$.

We also need, at a given place $z$, a cost at most
$$
              C\,\varepsilon^{-50(b+1)}|U|                         \tag{15}
$$
for a centered physical field of top at most $b$ with test $\psi^{q,z}$, independent of $q$ in (12). Here is a way to see the linear dependence on $b$. Use the proof of Expansion operators Lemma 2, with the one-label scale changes (21)–(24) of Expansion. For clarity, between consecutive interior levels $n,n^+$ tune the label at $n^+$ by a label at $n$ with the same profile, modulo separated nulls. For a weight-$u$ input the matrix $T'_n$ satisfies
$$
    |(T'_n-1)_{vu}|\le C_\delta\min(a_n^{1-2\epsilon},
                                             a_n^{v-u-\delta}).
                                                                  \tag{16}
$$
The second estimate, when stronger, follows from (11) and the inverse bound $|I_{n^+}^{-1} U|\le C_\delta M_{n^+}^{u-4+\delta}|U|$ on a fixed weight-$u$ input, with the factor $a_{n^+}^{-4}$ from the profile. Neighboring interior levels have subpower ratio by (4). For the first estimate test the tuned difference at fixed distances using (13) with $k=1$ at scale $n$ and order $b'$. For a normalized input of weight $u$ the error is at most $C a_n^{b'+1-u-2\epsilon}$, since the thin input costs $C_\delta a_n^{-u-\delta}$. Both profiles differ from evaluation of their fields at $z$ by $O(a_n)$ in such tests by (3). Use a separating finite set as in section 1, absorbing $O(a_n)|T'_n-1|$. This proves (16). Proper centering only changes the error by the vacuum value of the residual.

Start at the first interior $n_1$ with $M_{n_1}\ge\varepsilon^{-4}$, so $M_{n_1}\le C\varepsilon^{-5}$. For the field remaining there the estimate costs at most $C\varepsilon^{-30-5(b+1)}|U|$. Indeed give this one field of width $a_{n_1}$ the amplitude $a_{n_1}^{u+\eta}$ in its fixed coordinates. The singleton proof (6)–(9) applies with this width directly, with no need of the relation to another internal point. Between $l_0$ and its own resolution it uses the linear total norm decay, above it the temporary polynomial weight. The change of this weight on terms with other groups is paid by their cover as above. At $l_0$ it needs just one factor $\lambda$ at the freeze. For centering the mean use the same one-insertion bound. This avoids an unspecified dependence on the high derivative order of a generic smooth test estimate.

The propagated vector at any intermediate $n$ has component bounded by $C_\delta\min(1,a_n^{v-u-\delta})|U|$. When multiplying (16) in decreasing scale order, for a term with $p$ nonidentity factors take the summable $a_i^{1-2\epsilon}$ bounds, and for $p\le 2b+2$ one can also use the total increase in weight, with the loss per step as small as needed. More explicitly use a small positive fraction of each first bound for summability and the remaining fraction of the better bound for the weight increase. For $p>2b+2$ half of the first exponent per step already suffices, or keep $3/4$ for this estimate. Thus each residual in the telescoping expansion costs at most $C\varepsilon^{-30-3(b+1)}\Xi_n^C a_n^{b'+1-u-1/10}|U|$ by (13). These costs are summable for $u\le b'$. The residual numbers after centering obey the same bound by taking the vacuum value. This proves (15).


Two points of detail about this argument are useful. In (16), the input at $n^+$ in thin coordinates of level $n$ has a support ratio at worst $\Xi_n^{-1/\sqrt{\lambda_n}}$. For this **one** label use Expansion (8) directly, with its subpower cost and the linear estimate for the scalar below $n$. The proof of (13) needs no amplitude (5) in this case. Also, for all the tests at fixed distances of a tuned difference at a given place use (13) with a fixed small $\varepsilon$, with ordinary smooth labels in the other groups as in Expansion operators Proposition 1. One may put the cluster and the finitely many separating measurements in a ball of radius $1/16$ and choose the half-unit reflection grid shifted by a multiple of $a_0$ to leave a fixed margin. There are at least 16 such shifts modulo half a unit. They preserve every lattice and the link-plane reflection argument. Thus the fixed-distance constants can be uniform in the position.

## 5. From the cost to a pointwise exterior estimate

We make explicit the passage from a new subtraction at every place to the **same** local coefficients everywhere. Take the normalized $A_f$ of (5). Apply the finite coordinate measurements of section 1 to $A_f$ first using the basis smeared with $\psi^{q,z}$ instead of point evaluation, including the unit. The matrix of this change on the finite probes tends to the identity by (3), hence has uniformly bounded inverse. Call the resulting coefficients $D$ including the unit. They are independent of $z$ by continuous translation invariance. They differ from the coefficients obtained by (10) at any given place, including the scalar, by at most $C r^{b+2/5}$. In fact one uses (13) on the fixed tests, including the vacuum test, since
$$
        \Xi_q^C M_q^{-\theta+\epsilon/2}
                 \le C r^{b'+1-1/20}\le C r^{b+9/20}.              \tag{17}
$$
All the bounds survive subsequences for any fixed smooth cluster. For any finite product of such clusters take the choices jointly before this comparison. Their actual translation-invariant coefficients $D$ are determined without any of those subsequences. Equations (11), (13) and (15) now give, for the difference $Y=A_f-O(D;\psi^{q,z})$ at **any** place, and for the reflected difference,
$$
           \text{cost}(Y)\le C\,\varepsilon^{-60(b+k+1)}r^{b+2/5}.    \tag{18}
$$
For the unit use its constant value. The coefficient $D_0$ is bounded by $C_\delta r^{-\delta}$ also directly by (3). If using fixed probes that do not themselves respect reflection, conjugate and reverse the entire decomposition for the reflected cost. The cell bounds are invariant under these operations.

The slab operator $\mathbf Y_t$ is defined on positive word classes by inserting $Y$ in the middle of a Euclidean gap of length $2t$, with $Y$ centered at the origin relative to that middle. The operator estimate is
$$
                   \|\mathbf Y_t\|
                \le C t^{-60(b+k+1)} r^{b+2/5}.                     \tag{19}
$$
Here the word inside $Y$ has strictly disjoint individual supports in space-time, with no requirement that their time projections be disjoint. We recall the argument for this use of the cost. Apply Cauchy–Schwarz repeatedly to the norm on a fixed vector $[F]$ as in Expansion operators (17). The last expectation has a column of $2n$ alternating $Y$ and its reflection with centers separated by $2t$, $n$ a power of two. It occurs to the power $1/n$ in the bound for the **square** of the norm. Choose shifts of the reflection grid and a partition of the fixed test $F$ as in Proposition 2 there. The width of the cluster is $O(a_q)$, less than $t/4$ by (12). The column alone has margin $t/2$ to the chosen faces. To see the uniform choice, its time step divides $1/2$, so the compatible good shifts contain an open interval modulo $2t$, and the two end tests are translated relative to one another by $4nt$, which takes finitely many values modulo $1/2$. After partition of the end tests one can avoid the finitely many end coordinates and keep a positive margin for each piece. The word can first be translated as a whole in four-space before choosing the measured expansions at these shifted locations. In the bounded number of end cells use only the ordinary smooth products, which occur in finitely many configurations for fixed $t,F,Y$ up to half-unit translations. In the other cells apply (18) and the reflected filling. There are at most $8nt+2$ cells of the column, so the per-cell constant to the power $1/(2n)$ contributes a bounded factor. The end constants disappear in the root limit. This proves (19). For other $t$ decrease $t$ to a comparable reciprocal multiple and add the spare heat on both sides. This step uses a **single translated** residual. A fresh uncorrected tuning at each place could not be used in the norm power.

Now let $W$ consist of point fields in the exterior of the original cluster. Choose the rotation in the proof of (3) for the full list including the center. Use normalized smooth approximations (5) on the rotated internal points. All their time projections stay ordered with the same relative margins when $r$ is small. The exterior points have time gap at least $c_W H$ from the whole cluster. Apply (19) with $t=c'_W H$ between them. The exterior heat cost from (3) is bounded by $C N(W;\{z\})$. The same bound holds with any of the multipliers from section 1, since their norms are bounded, they commute with the heat and fields, and the separated functions with them rotate as in Vacuum multipliers section 2. Thus $Y$ satisfies the error estimate in (2), with $2/5$ in place of $1/4$, for this orientation and these smooth approximations.

Here is the error in removing the approximations. Choose all $f_i$ with vanishing moments of positive order through an integer $p$ with $\alpha(p+1)>b+2$. By (3), replacing each profile by evaluation of a point contributes at most $C(\sigma_i/D_i)^{p+1} N(W;\{z\})$ to the **normalized** expression. Use slack smaller than $\eta$ in (3) and telescope in $i$. All intermediate positions remain at distances bounded below by fixed fractions of the original ones. The moments of $\psi$ and (3) bound the error of replacing the output by a point by
$$
       C\sum_{u\le b} r^{u-\delta} a_q^{p'+1}
                      H^{-u-p'-2}\,N(W;\{z\}),\qquad
                     p'=4(\lceil b\rceil+2).                        \tag{20}
$$
These bounds fit inside $C r^{b+2/5}H^{-70(b+k+1)}N(W;\{z\})$ by (4). Undoing the normalization (5) costs at most $N_r(A)$.

The orientation-dependent output can be compared to the measurement projection $\pi_b^z$ with an error **independent of $H$**. Indeed at fixed separated test positions, without rotating them into any particular time order, (13) for the tuned smooth difference gives (17) against the fixed smooth measurement words as explained after (16). The measurement locations can all be taken in a small ball as there, with fixed margins under all simultaneous rotations. The estimates are uniform in their rotations and in the shapes used in (5). On these tests the smoothing errors use (3) at fixed exterior separation. The entire rotated expansion, turned back, therefore agrees to $C r^{b+2/5}N_r(A)$ on the fixed measurements with the actual point product. Since the map is exact on the finite output list, the coefficients differ by at most this amount. Evaluated against $W$ the extra cost is at most $C H^{-b-1} N(W;\{z\})$. This proves both inequalities in (2) for a simple factor, with room in the powers. In particular the comparison does not require continuous rotation covariance of an interacting **coincident** prescription.

## 6. Free fields and products

For Maxwell the same result follows by the Wick theorem. Contract all internal pairs in the small cluster, leaving the remaining legs in a joint normal order. An internal pair costs at most $C D_i^{-v_i}D_j^{-v_j}$ for the dimensions of its two legs, by the explicit massless kernels. Each remaining leg has dimension $v$ and leaves a factor $D_i^v\le r^v$ in the normalized bound. Taylor expand these remaining legs at $z$ through total top $b$. For a Wick monomial of weight $u$ the coefficients therefore cost at most $C r^u$ in the normalized units. In the remainder every surviving leg in an expectation is paired with an exterior leg. Pay the exterior leg by its own distance in $N(W;\{z\})$ and pay the differentiated interior leg by $H^{-v-j}$ for its derivative order $j$. Thus each such factor costs at most $(C r/H)^{v+j}$ after the Taylor power. Since $r/H$ is small and each omitted top is at least $b+1/2$, this also handles a term whose uncontracted weight already exceeds $b$ without increasing the exponent of $H^{-1}$ with that weight. This proves (2), again using the finite probes to fix the output.

For a mixed word first reorder by factors and use the estimates for each, with slack in (1) divided among the factors. Each internal distance in a factor can only increase on deleting missing legs. Use the same exterior bound with the divided slack. Telescope the errors, using (3) on untouched factors. In a projected factor its $u$-component costs at most $C r^{u-\delta}H^{-u-1}$ in these units for arbitrarily small fixed $\delta$. In proving this statement take (11) with that loss, and the corresponding smaller slack in (3). The omitted local tensor outputs have total top at least $b+1/2$. Thus the errors fit (2) by choosing the $\delta$ losses in the product to sum to less than $1/16$. The number of factors is fixed. One can take $C_0=200(l+2)$ in (2). Return to the fixed product projection using the finite probes as before. This comparison is done in the untwisted product, where they separate all the labels. The ultimate estimate holds in every specified sector, since it applies to each factor with its bounded multiplier. It also holds for the normalized full sum with $c\ge1$.

The analytic use below is that even when the input is an integral of products with many different internal distances, the cost is **additive in the absolute integral** and the exponent of the exterior loss is independent of the exterior word. Equation (2) is a finite-order expansion in local fields, without any assertion that the expansion converges when $b\to\infty$.
