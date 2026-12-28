# Independent scientific review of marks on polynomial arguments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root/equation_scope, independent same-family internal AI reviewer.
28 December 2026 UTC. Input **bcc81d35fe4d15415e41fb99c210034f8fbc4871**.
Implementation **154bbfe5b36468ff5b50bcac7fb98ecbde00cc2f**, tree **4b652d08c5428182c32ecf62e615e26a6bbcf54f**.

**Scientific ACCEPT** for [Marked (1)–(8), §5](overlap_marked_action_dec29.md), blob **40c9600e83c27cd5b4ae3c06609997c85d815ed0**, on the stated completed polynomial arguments of E12.2. The previous HOLD on separately varied measured transport factors remains. No grade decision or cross-family clearance.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic links, four antiperiodic spin axes, fixed orientation, smooth positive collar times Wilson weight, positive exponent, trivial imposed center, zero angle, all saturation strata and one original signed denominator. Retain the cited hypotheses, common delays, coupling and zero-energy selections. Use the ordered shared substitutions of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, Proposition 118.6 and Lemma 118.7, pp. 954–955. Remove the cutoff at fixed selected equal period before the local period limit.

## 1. Velocities and source restriction

[Finite (2)–(3)](full_amputated_susy_contacts_dec07.md) and [Coefficients (1)–(3)](overlap_local_ward_coefficients_dec28.md) give the raw shift coefficient $2/g_0$ on the Clifford clover applied to the commuting spin profile $\xi$. Transposing with $\xi^TC$ on the left uses $\gamma(F)^T=-C\gamma(F)C^{-1}$ for clover $F$ and charge matrix $C$. In $g_0Q_\xi$ this gives $-2$ and the left deletion sign $(-1)^{j-1}$ at the $j$th odd slot. Moving the link velocity to the left cancels the slot sign. The two endpoints have the same sign, including across a spin seam. An inverse link contributes the minus from differentiating the inverse.

With slot and connection weights $h_N,t_N$, current multiplier $Z_N$ and relative gauge coefficient $q_N$, [Breaking (2)](overlap_schedule_breaking_dec26.md) and [Current (1)](overlap_marginal_current_dec27.md) give the following transposed coefficients for $R_N=-Z_N(\mathcal E_1-q_N\mathcal E_2)$ in spin and endpoint order,
$$
 \frac{(-Z_N)(-2)}{h_Nt_N}=\frac{2Z_N}{h_Nt_N},\qquad
 \frac{(-Z_Nq_N)g_0^2}{2h_Nt_N}.
$$
The gauge equation already carries the outer minus in [FE (16)](overlap_schedule_field_equations_dec26.md). The centered formula retains the half-overlap kernel $(1-D)C^{-1}$, the one-slot terms and the skew second derivative. Field order is restored once on the entire coefficient. The raw coefficients alone do not replace these centered contacts.

For the even physical exponentials in (1), $T(\eta)U=T(\eta+\zeta)$ identically in the square-zero sources. Multiplication by the inverse needs only constant term one. If $T=T(\eta)$, left derivatives give
$$
 \partial_l\partial_m(TU)-(\partial_l\partial_mT)U
 =-(\partial_mT)(\partial_lU)+(\partial_lT)(\partial_mU)
     +T\partial_l\partial_mU.
$$
Contracting with $\tfrac12 B^{lm}$ for $B=\dot D C^{-1}$ equates the first two contributions by antisymmetry. This proves (2), also when the two hits are on distinct factors. The restriction in the factored coefficient removes exactly the supports missing the mark. A differentiated shared subtraction is included once on its full source set. The same restriction acts on both incidents of Current (5), and on the singleton and difference incidents of [Projection (2)–(3)](overlap_curvature_projection_dec27.md). Keep the summations by parts for the rooted estimates even though the summed operations vanish.

## 2. Earlier contacts and the observation

For $B\subsetneq A$ nonempty, let $\theta$ indicate intersection with the marked set $L$ as in (3). The first occurrence of a mark in $A\setminus B$ has coefficient
$$
 (1-\theta(B))\theta(A\setminus B)=\theta(A)-\theta(B).
$$
Reducing the previously marked $B$ supplies $\theta(B)$. The signed sum therefore has coefficient $\theta(A)$ on every extension in [Null (18)–(20)](overlap_schedule_null_operators_dec26.md). For the sign, moving $B$ first and then $A\setminus B$ past the complement performs the same permutation as moving $A$ first and ordering its two parts inside $A$. Both internal orders are retained. The equality holds before converting the source word. It applies to all three extensions, namely the negative field incidents of FE (18a), the row acting on remaining labels and the small-array subtractions. The scalar acts on the root test. This gives (4) by induction, including at any higher fixed Taylor order.

For the secondary row $R_N(A,\beta)$ of [Incidence (5)](overlap_variation_incidence_dec27.md) write $T$ here for the complementary product and $u_Y$ for the pullback of the observation. Incidence (1) gives
$$
 \omega_{d,N}(R_N(A,\beta)T u_Y)
  =\omega_{d,N}((\delta_{R_N(A,\beta)}T)u_Y)
       +\mathcal I_N(R_N(A,\beta),T;Y).
$$
The first term has already propagated. The second must be subtracted with the same sign and $\theta(A)$, giving precisely the minus of (5). No primary derivative of $Y$ occurred in (1). For all labels marked, adding the operation on $Y$ of Incidence (3) restores the primary derivative and cancels the secondary differences. For the empty mark everything in the polynomial operation vanishes.

The inclusion-exclusion in (7) gives $1-\mathbf1_{B\setminus A\ne\varnothing}=\mathbf1_{B\subseteq A}$. Inverting over supersets leaves $\mathbf1_{A=B}$. This determines intersections of distinct argument labels even when their profiles agree.

## 3. Limits and normalization

For each primary separately, Null (21) on the incident list alone has a convergent left side by Current §3 and Projection §2. The lower sets are completed first. At relative multi-index $\beta$ use the test $g(x_0)\xi^\beta\chi(\xi)/\beta!$ of [Contacts §2](overlap_full_action_contacts_dec26.md), with $\xi$ now the relative coordinates and $\chi=1$ near zero. The connected detector matrix is injective on the fixed complement. The term $C a_N^{1/20}|c_N|$ in Null (17) can be absorbed at large cutoff for spacing $a_N$ and field coefficient $c_N$. The vacuum then supplies the number. This argument precedes all mark restrictions.

By (4) the propagated block is zero or the entire bounded-coordinate block. On adding a label of top $\Delta_i$ the weight changes by $\Delta_i-4$. At each parity the next unsubtracted weight is at least one higher. For level ratio $L_{l+1}$ the factor $L_{l+1}^{1/20}$ from Null (16) therefore leaves $L_{l+1}^{-19/20}$ before the fixed losses of [Output (3)–(4)](overlap_variation_output_dec27.md). The finite subset sum preserves the $a_N^{1/20}$ bound at fixed observation level and period. Incidence §2 gives the Taylor remainder of order $a_N$ for the common sufficiently large order. [Weak graph (1)–(2)](overlap_variation_graph_dec27.md) applies to the whole conditional density with the fixed polynomial costs before testing by a joint Borel array. There is no growing projection multiplying a completed error.

For the current direction $V_J$ and the independent direction $U_*$ of [Rank (5)](overlap_gluino_rank_dec27.md), [Calibration (1)–(2)](overlap_completed_calibration_dec28.md) cancels the gauge coefficient exactly in the first line of (8) and leaves $\beta_N(U_*)$ on the gluino equation. The bound on $Z_N/|\beta_N(U_*)|$ tends to zero at fixed period. Thus the second and third limits in (8) are respectively zero and $\mathcal A(V_J;L)$, since $q_N\to1$. Their difference has the negative sign for the original variation. The two independent readings of Rank concern measurements. These limits do not annihilate the unrenormalized shift or force a nonzero response on each polynomial.

In [Null (12)](overlap_schedule_null_operators_dec26.md) put $\Phi=\mathrm{id}+Y$ for the source substitution and $r$ for its scalar. With constant direction $\xi_{V,f}$, vector field $X_{V,f}$ and number $b_{V,f}$ of Null (7), conjugation gives
$$
 \begin{aligned}
 D\Phi\,(\xi_{V,f}-X'_{V,f})&=\xi_{V,f}-X_{V,f}\circ\Phi,\\
 b'_{V,f}&=b_{V,f}\circ\Phi+Dr[\xi_{V,f}-X'_{V,f}].
 \end{aligned}
$$
Here $D$ on a source map denotes its derivative. Restricting after this calculation retains mixed source sets in both lines. On a singleton current plateau, the local second derivatives of $\Phi,r$ on the current direction and active source vanish by separation. Since $D\Phi(0)=1$, the linear field term is unchanged. The remaining scalar change $-Dr(0)[X_{V,f}^{(1)}]$ for the degree-one field term cancels its change of representative in the product. [Line (4)–(5), §5](overlap_physical_current_line_dec26.md) has separated gradients. The reflected pair thus keeps the same phase convention and translation coefficient $a(a^{-1/2})^2=1$ for the positive flux coefficient $a$. A curl contracts an antisymmetric tensor against commuting second derivatives.

I verified the 17 direct local pins and 230 further pins in those inputs. Finite checks covered 104,372 double-derivative identities, 234,004 nested shuffle and mark cases and 21,343 incidence inversions. They test the finite algebra only. The result is for the specified contact prescription and its allowed conjugates. It assigns neither a separate path derivative inside a joint measurement nor an individual internal leg of a shared subtraction. It gives no scheme-independent split into pure equations.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
