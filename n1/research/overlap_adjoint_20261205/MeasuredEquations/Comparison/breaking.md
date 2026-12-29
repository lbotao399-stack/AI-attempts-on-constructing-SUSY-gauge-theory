# Current differences in the comparison for the complete breaking

Use [Comparison](README.md). This part concerns the physical output on the common measured graph with the independent even probes of [Curvature (1)](curvature.md) allowed. The graph is read by joint bounded Borel tests. We apply the earlier curvature estimates on their physical domain, with no extra history read. Keep all sublist and test hypotheses of [Limits §2](../limits.md). In particular we take coefficients of **fixed** degree, with the two counting-square budgets and the allowed shrinking probes. We do not make an assertion about a source whose degree grows with the cutoff.

The related [comparison of Claude Opus 5.6, PR #1577](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d292d89c47d981d624ae2f2d464dafaac9754d68/n1/research/overlap_adjoint_20261205/overlap_breaking_measured_coefficients_dec29.md) identifies the common unmeasured coefficient family by convergence to the same completed tensor. Here we give an explicit placement rule on the surviving gauge singletons, compare at fixed physical resolutions, and treat the even curvature slots and the individual far gauge hits. We state the position of the differences because the input and terminal tests can give different readings even if a singleton survives all events.

## 1. Physical labels and derivative placements

Use both chiralities with their own coefficients, the original six terms, and the common trajectory. Write $F=Z_N\mathcal E_1$, $A=Z_N\mathcal E_2$, $\delta$ for the **positive** central profile difference, and $J_N=J_N^\sharp+J_N^\flat$. By [Rows (3)–(5)](../../overlap_breaking_multiple_rows_dec28.md), at each slot
$$
 \begin{aligned}
    Z_Nb(f)=\sum_{i=1}^6 Z_Nb_i(f)
              &=r_N J_N^\sharp(\delta f)+F(f)-A(f),\\
    \sum_{i=1}^6(P_i+e_N^i J_N/q_N)&=r_N J_N^\sharp-J_N/q_N .       \tag{1}
 \end{aligned}
$$
Here $P_i$ in the second line has its derivative stripped off as in [Measured (1)](../../overlap_breaking_multiple_limits_dec28.md). The first equality holds inside the finite physical products with their local rows, by the full shifted summation at the original sites in Rows §3. Keep the same rooted mixed recursion before using the cancellation of sums. In this note the measured extension of the second line is for the **whole** breaking or sums represented by its first line. The six parts on the original domain retain the separate products of Measured.

Expand (1) in every breaking slot. Treat the sharp current as a physical label on the differentiated **input**. Allow further physical polynomials and either equation. For the two original equations use the following pair of data $(R,P)$ consisting of the literal and the current before its difference:
$$
                       (F,0),\qquad (A,J_N/q_N).                  \tag{2}
$$
Apply the initial product choices and the physical pair events of [Batches §1](../../overlap_dimension_four_batches_dec27.md) and [Events §4](../../overlap_original_current_events_dec27.md) on the current labels $P$ of (2), using the basis before the difference. On every label consumed by a block use $P$ on its input difference, including inside numbers. A consumed zero gives zero. Retain an identity branch for a continuing zero singleton. A terminal branch has a set $S$ of surviving singletons from (2), other retained physical labels, and a test operation $\mathcal B$ including all the consumed derivatives. Its surviving variables are at fixed gaps. Put all ordinary fields and currents at the retained start $t$ with their scalar changes and references. Use the same family on every sublist.

For a surviving variable $i$ let $u_i$ denote $\delta_i$ on the input, $v_i$ the same difference on the resulting joint test in the coordinate of this singleton. For a map $B$ on tests set
$$
                   \mathcal D_i B=B u_i-v_i B .                   \tag{3}
$$
Products of these maps commute for distinct surviving variables. For a subset $T\subseteq S$ put $R_i$ at $N$ in $T$ and the undifferentiated physical currents $P_i$ at $t$ on $S\setminus T$. The test for this term is
$$
                  \left(\prod_{i\in S\setminus T}\mathcal D_i\right)
                                 \mathcal B\,\Phi .                  \tag{4}
$$
Keep all operators in the original slots with their prescribed permutation sign. Sum over $T$. On each nonempty $T$ perform the full measured completion [Equations (9)](../equations.md) on the surviving literals, or add the corresponding jets. On empty $T$ use the ordinary retained measurement. This is the first rule.

For a second rule at the **same starts** use $G_A\mathcal B$ in (4), where the mask in [Contacts (2)](contacts.md) is taken over the continuing positions, using the unpaired fermionic sites before any hit. Here the subscript on $G_A$ refers to the unpaired set, unrelated to the letter for the gauge equation. Do not add jets to this second rule. The even clovers have no mask. In the earlier prescription [Measured (4)](../../overlap_breaking_multiple_limits_dec28.md) the designated surviving currents can themselves start at $N$. The fixed-resolution comparison here is between the two specified rules. We compare to that earlier prescription in the limit on its domain.

## 2. Why the current term in (4) is needed

With one surviving gauge label the terms are
$$
       A(B\Phi)+q_N^{-1}J_N\big(B\delta\Phi-\delta(B\Phi)\big),    \tag{5}
$$
where $B$ denotes the branch map used. With several positions expand the ordered choices of Measured (4) into $R$ on the resulting test, $-P$ on its output difference, or $P$ on the input difference. Holding the set of literals $T$ fixed gives exactly (4). Each of the other positions supplies the two terms in (3). No current slot changes parity and no additional interchange of odd positions occurs. This calculation holds before choosing starts for the resulting current terms. For instance for a surviving position on which $B$ is multiplication by a smooth close or far factor $h$ in a common lift, (3) acts by
$$
       \frac{(h(x)-h(x+a))\Phi(x+a)
                   -(h(x)-h(x-a))\Phi(x-a)}{2a}.                    \tag{6}
$$
It can be nonzero on the transition annulus even when the singleton was never consumed. For $G$ on the final variables the exact identity
$$
       (GB)u_i-v_i(GB)=G(Bu_i-v_iB)+(Gv_i-v_iG)B                   \tag{7}
$$
also retains the two shifted masks. If the term involves no placement change at $i$, $Bu_i=v_iB$, so it reduces to the literal in this slot, with the other operations unchanged. The distributional support of (6) is within the event region enlarged by the shifts. The same statement for a composition follows from (7) with the intermediate difference on the variables of the intermediate term. These finite facts are formalized in [MeasuredDifferences](MeasuredDifferences.lean), including the identity for arbitrary ordered lists. The fixed spin lifts are used at each shifted copy.

## 3. Comparison at the terminal branches

Let $\mathsf{E}_{\rm ph}$ denote expectation in the original normalization, with only the indicated physical product. Write $\mathfrak m_{K,N}$ for the actual discrete measured comparison, including (2) of Curvature for the even list and the prescribed births, connector positions and signs. Give the physical hierarchy without the measurements the **same** pair events and starting choices temporarily. The target on a terminal branch uses only physical fields. In all of $S$ put $P_i$ with the **input** differences, i.e. apply $\mathcal B(\prod_{i\in S} u_i)\Phi$.

For each fixed branch, both rules of §1 have difference tending to zero, first in cutoff at fixed $t,d$ up to the retained-start error and then in $t$, from
$$
       \operatorname{sgn}\,\mathfrak m_{K,N}\otimes
          \mathsf{E}_{\rm ph}\big[
             \text{the target on the branch at the original start}
                              \big].                               \tag{8}
$$
The signs include the coefficient in the original expansion (1). Here and in what follows limits are in total variation on the fixed measured graph. We give the argument since a bare smallness estimate for $A$ would be incorrect at a general physical collision.

1. For $T\ne\varnothing$, Equations (11) with [Curvature §1](curvature.md) gives arbitrary-power decay for the first rule, also with the jets chosen to the requested order. The physical multipliers and all their differences in (4) have uniform smooth bounds at the fixed resolutions. In the second rule use the very same identity at fixed pairs, with the numerical tests obtained from $G_A\mathcal B$. The nonempty pieces needed to pass back to the literal are small even in the sum of their variations by [Contacts (3)](contacts.md) and Curvature §§2–3, with $s=|T|$. If a difference acts on $G_A$, the whole test and its prescribed derivatives remain uniformly bounded, with the same reduced gaps. The row factors of (2) have exactly the $M^{1/2+\epsilon}$ allowance by [Physical estimates §2](../Physical/estimates.md). This proves the vanishing of every term with a surviving literal. For the change in each separate measured hit, the estimate is (4) of Contacts, including the power for a field at a clover leaf.
2. For $T=\varnothing$ the currents are at $t$. Use [CPairs §2](../../overlap_local_ward_curvature_pairs_dec28.md) with no microscopic insertion and [Sewing §4](../../overlap_joint_schedule_sewing_dec26.md). In the second rule the difference due to the mask is confined to nonempty unpaired sets. At fixed $t$ their contributions still tend to zero by [CPaths (2)](../../overlap_local_ward_curvature_paths_dec28.md) and its no-insertion case, or by the corresponding comparison without clovers. More explicitly, at fixed physical arguments (2) of Contacts acts by bounded deterministic factors on each unpaired site. Expand differences of their products by the finite product rule **with both shifts**, using the smooth derivative bounds for each factor. Equivalently integrate the derivative on the short segment and use its ordinary product rule. At each such evaluation one still has the bounded deterministic site weights needed in CPaths. Tensor expansions on the fixed physical boxes as in [Sites §2](../../overlap_joint_currents_sites_dec28.md) are absolutely summable on increasing the input seminorm. In these expansions fixed-shift differences of the masks have uniformly bounded mixed smooth norms in the physical variables. One can use a separate Fourier expansion of each site factor, keeping the other variables fixed, with a uniform summable envelope on its coefficients. This keeps the site weights factored for the column estimates. Only after the unpaired contributions have been bounded may one set the mask to one in the comparison. Thus in both cases we have the same discrete factor and the unmeasured physical product on the test (4) with $B=\mathcal B$. The error at fixed $t$ is $o_N(1)$ on the specified test sets. Replacing this unmeasured retained product by the original-start product has error $C M_{s_0,t-1}^{-1/20}$ at a fixed observing level $s_0$, by [Hybrid (1)](../../overlap_original_current_hybrid_dec27.md). The measured comparison is uniformly bounded on its stated budgets.
3. In the expansion of (4) with empty $T$, the all-input choice gives exactly (8). A zero current makes this assertion immediate. Otherwise each other choice has at least one $P_i$ on the **output** derivative of the full resulting test, after the other differences. For such a choice its physical value is small. On the separated original-start product replace $J_N(\delta\,\cdot)/q_N$ at that position by $A$ on the resulting test. The error is at most
$$
        C_{\epsilon,d}\big(y^{-1/6+\epsilon}
                                +M_{s_0,N}^{-1/20}\big)              \tag{9}
$$
at the fixed resolutions by Measured (2) and [Several §§4–5](../../overlap_breaking_multiple_products_dec28.md). Indeed the difference is a bounded linear combination of $F$ and the six brackets, with the other arguments ordinary physical ones and a bounded number of profile differences. The remaining $A$ is a literal gauge equation beside physical fields at positive gaps, hence smaller than every fixed power by [FE Lemma 2(b)](../../overlap_schedule_field_equations_dec26.md) with the polynomial allowance for $Z_N$. No physical incidence terms across distinct terminal arguments survive on this support. This proves (8) after adding the finitely many choices. It is important that the disappearing derivative in this step is the one on the **full** resulting test, which can include the event multiplier.

These arguments give the iterated estimate at fixed resolutions by the sum of the stated errors. They do not assert that (6) vanishes separately. It is the combination with the input derivative in (5) which supplies the required current reading.

## 4. The same physical coefficients

Use the unmeasured hierarchy of [Local (1)–(5), (9)–(10)](../../overlap_local_breaking_expansion_dec29.md), **including** the local terms containing more than one breaking. Write $L$ for a physical list, $K$ for the separate measurement and $H\subseteq L$ for the breaking slots. With the row positions first, the unchanged field-order identity is
$$
 \begin{aligned}
 [L]_N&=\Big(\prod_{i\in H}Z_Nb_i^{\rm full}\Big)[L\setminus H]_N\\
 &\quad-\sum_{\pi\ne\varnothing}(-1)^{|\pi|}\varepsilon_\pi
   \Big(\prod_{D\in\pi}\Lambda_N(D)\Big)
               [L\setminus{\textstyle\bigcup}\pi]_N .             \tag{10}
 \end{aligned}
$$
Here $b_i^{\rm full}$ denotes a copy of the sum of the six parts, and $\pi$ ranges over disjoint groups of two or more physical labels meeting $H$, with the signs of Local. In a joint profile (10) means the multilinear extension of the displayed operation on independent arguments. Use exactly the vectors and numbers of Local (4) in $\Lambda_N$. In particular none of their coefficients is fitted again with measured labels present.

There is a finite check concerning the order of operations in (10). On raw arrays before any events write $\tau_p$ for the shift $X\mapsto X+p$ and $H_0$ for the scalar exponential times the creation exponential of [Equations (2)](../equations.md). Before measured coefficient extraction,
$$
   \mathcal M\left(\Big(\prod_{D\in\pi}\Lambda_N(D)\Big)Q\right)
      =\left(\prod_{D\in\pi}\tau_p\Lambda_N(D)\right)\mathcal M Q. \tag{11}
$$
Indeed $\tau_p$ is an even algebra homomorphism and $H_0$ is even. Put the gauge measurements in once. In particular the product of the individually measured factors would count the same scalar pairs, shared births and creations several times. Equality (11) holds with the *same* $\Lambda_N$ at every cutoff and permits applying (10) inside the original common measurement. On a raw coefficient this does not prove smallness of the change to the completed prescription.

Now denote either completed rule above by $\mathcal C_N(L;K)$. After the order of limits of [Limits §3](../limits.md) the comparison is
$$
 \boxed{\displaystyle
     \|\mathcal C_N(L;K)-
       \operatorname{sgn}\,\mathfrak m_{K,N}\otimes
              \mathsf{E}_{\rm ph}[L]_N\|_{\rm TV}\longrightarrow0 .} \tag{12}
$$
Use the pushforward to the fixed common graph throughout. To see this, (8) has all the physical current replacements on the input differences. At a fixed branch their parent labels are $r_N J_N^\sharp-J_N/q_N$ for each complete breaking. The estimates of [Events (1), (6)](../../overlap_original_current_events_dec27.md) remove all pair events on these **physical** products at cost $C\sum_E M_{0,q_E}^{-1/8}$ on the fixed test norms. Use only the initial product changes in common with (10). In particular keep every change used in defining the target current when transporting its components. No replacement is needed for a separate starting label of higher dimension. The bounded discrete factor multiplies the estimate only after the preceding comparisons. With no pair events, (1) and Measured (2) give a uniform comparison to $[L]_N$ itself by expanding the differences of the two expressions in one slot at a time. They are $F$ and $A-J_N(\delta\,\cdot)/q_N$ with opposite signs, on **normalized** products. Several §§4–5 again give (9), now including all physical contacts. In an all-physical current list the central difference can be replaced by the derivative at a cost $C a^2$ in the fixed higher seminorms by Rows §3. This proves (12). The physical marginal in (12) is exactly the bracket (10). No term of its possibly divergent inverse sum has been estimated separately by multiplying it by a small limiting error.

On any fixed graph and word choose the onsets in this order, first cutoff at fixed event resolutions, $t,d$, then $t$, then the physical resolutions and finally the selected periods for the local tests. Use [Joint §§2–5](../../overlap_joint_schedule_limits_dec26.md) and CPairs §§2–3 for the fixed measured limits. At each finite stage the additional bounds involve only finitely many sublists, smooth norms, weights and geometries, with the same restriction of the physical product and the measured prescription to each sublist. Enlarging onsets as in Local Corollary 4 implements this order on the common selection. This also works on any prescribed finite set of bounded test classes for which the measured estimates are uniform. Formula (12) uses the moving discrete factor so it needs no claim of convergence for every moving unit vector.

Consequently the limit on both prescriptions is the measured factor of the enlarged list times the physical product with $-J^\flat(\partial f_i)$ in all breaking slots. This gives the earlier value of Measured §4 on its domain. On the intersection with the one-row curvature prescription of [Ward limits §4](../../overlap_local_ward_limits_dec28.md) and CPairs, the identical clover pair factor remains inside the same gauge integral. In particular replacing one slot by $Z_Nb(f)+J_N^\flat(\delta f)$ has zero limit by (12), including its coincidences with the other breakings, physical polynomials and measured sites. In addition to the errors in §3 the coefficient loss for this last statement is at most $C(|r_N-1|+|1-q_N^{-1}|)$, by the second line of (1).

For a distinguished equation contact inside that complete breaking the physical operators are the difference of the two separate families of [Physical (2)–(4), (13)](../Physical/contacts.md), extended in the other slots by (1). The sharp current term is the ordinary physical distribution on its differentiated test. It has its own prescribed product, including coincident terms. The distinguished $F$ coefficients decay as $O(y^{-1/6+\epsilon})$. The distinguished $A$ coefficients converge to the contact operators of $J(\partial f)$ in the chosen complements. For their joint readings with the measurements, use (12) also on the shorter products with the field output of the contact, and with its numerical output on the restricted test. In this application the field coordinates converge in a fixed basis, and the scalar actions converge on compact sets of the requisite smooth norms, by the detector argument of Physical §4. Thus the replacements commute with the limit. The remaining measured equations have the separate estimates of §3. This argument does not identify the two microscopic transformations by declaring the gluino transformation zero. The independent normalization of those transformations is a different question from the two **equation** contributions in (1).

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
