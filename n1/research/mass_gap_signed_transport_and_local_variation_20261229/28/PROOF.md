# Ordered contacts on a restored history

The source names and line numbers below refer to [the source register](SOURCES.tsv). All public references use commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The operator calculations are per history and precede every norm or integration.

## 1. Original insertion and the side of the vacuum

Write $X(x)=\sum_i x_i X_i$ for a test **row**, $D_j=X_j^\dagger$, and $\beta(v)=\langle\Omega_+,v\rangle$. Words (1) uses $X=P_+J_{\rm spin}a^\dagger+P_-a$. The filled-plus ket is killed by $X_i$, so $\beta D_j=0$. This is the explicit [Words erratum, lines 1–8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efbafbcb5022c49b38caa9f1a00ebfb419678dd5/n1/research/overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md) to the original line 70. For instance the two plus slots of Words lines 134–139 give $X_1=a_2^\dagger$, and $D_1|12\rangle=-|1\rangle$. Using $D_1\Omega_+=0$ would erase a unit contact. No normalization by $\beta(v)$ occurs.

The intermediate Lean identities `Mixed`, `anti` and `vac` are
$$
 X(x)D_j v=x_j v-D_jX(x)v,\qquad
 X(x)X(y)v=-X(y)X(x)v,\qquad \beta(D_j v)=0.
$$
The pairing $\phi_j(x)=x_j$ is linear in the row. In canonical inner-product notation removal takes an antilinear vector argument. Pass the corresponding **row** when making a linear combination. CarBasis lines 46–64 and CarFields lines 17–35 give canonical adjoint and CAR conventions. [ChiralSlots](../XuGap/Sprint28ChiralSlots.lean) starts from those three canonical anticommutators in an orthonormal coordinate basis. On plus take the spin-rotated creation basis and its dual removal basis. On minus leave both bases unchanged. The cross-chirality scalar hit vanishes because distinct chiralities have different indices. The sum over all coordinates gives the displayed row identities by linearity. The filled-plus bra kills a plus removal and the empty-minus bra kills a minus creation. These two hypotheses yield the corrected vacuum side. `Chiral.bare_cancellation` uses only those canonical operator and bra laws together with the skew block structure. Instantiating the finite lattice Fock space and the actual histories remains a separate registration.

Startup (1) and lines 216–246 reconstruct the entire original ket. Keep the scalar gauge weight in the integration law. On positive support, a change of a repaired physical bond $e$ can be tagged on the ordered rotation product as follows. Freeze the reference, original choices, predicates, order and weights. Vary **every copy** of that endpoint after the group assigning the bond, by $U_e(\lambda)=\exp(\lambda A)U_e$. The original finite list of admitted hybrids stays admitted on some neighborhood of zero. Cross-hybrid rank congruences persist by local constancy. Rotation (2) takes each incoming wedge to its outgoing wedge, so the full product at each such $\lambda$ is the wedge for the varied endpoint. The projected rotation need not be unitary. Differentiating the resulting wedge by Words (6) yields the insertion
$$
 d\Gamma(G_e),\qquad G_e=[\partial_e\Pi,\Pi].
$$
This argument needs only the complete product identity on that neighborhood. It never interchanges differentiation with a series of local packing terms. Gauge zeros carry the original zero weight. At a hard decision the tag uses the base indicator.

This identifies a particular fermionic product-rule term. Startup lines 76–83 make bare regular entries scalar and freeze the $5b$ neighborhood of assigned flags in the individual exceptional derivative norm. An arbitrary replacement of a single $K_X$ can select just part of the sum. The whole-vector bound cannot be assigned to such a summand. The physical weight, external profiles and normalization can have separate derivatives.

## 2. External hits and the retained sign

For an ordered list $I=(x_1,\ldots,x_m)$, denote the operator product by $X_I$. Recursing from the rightmost letter, `incoming` proves
$$
 X_I D_j v=\sum_{r=1}^m(-1)^{m-r}\phi_j(x_r)\,X_{I\setminus r}v
             +(-1)^mD_jX_Iv .
$$
Deletion here is by position. The recursion preserves repeated coordinates. For $X_uD_j$ appended after $I$, the last letter gives $+\phi_j(u)X_Iv$. The order $D_j X_u$ has no such internal hit. `both_orders` checks that their sum has exactly this value. For an uncentered bare field use $i(X-C^{-1}X^\dagger)$. The source contraction is $-(C^{-1})_{ji}=(C^{-1})_{ij}$ before the two factors of $i$. There is no bare field phase on the generator $d\Gamma(G_e)$. Unequal births still require Chain (5).

Let $b_o$ be a retained row of $B_t$. For a test list $O$, Chain (2),(4) evaluate the carried creator as right exterior multiplication by the column $(\phi_j(b_o))_o$. `probe` stores the test in reverse so cons appends the operator nearest the ket. `push_creator` derives the right wedge recursively, with positive sign at that last position. It holds even on odd intermediate kets.

The distinction between the 1455 blocked-ket formula and the Retained convention matters for signs. Directly probing $\mathcal C X_I v$ gives $\beta X_{b(O)}X_Iv$. Retained lines 24–29 and Joint Variation lines 77–85 prescribe $T_I(O)=\beta X_I X_{b(O)} v$. `swap_blocks` proves the conversion factor $(-1)^{m|O|}$. The factor preserves the coefficient norm but cannot be dropped in a signed identity. For $m=|O|=1$ it is minus one.

In the prescribed order, write $L_jx=\phi_j(x)k$ and $\partial_L X_I$ for the sum with one row at a time replaced by $Lx_r$. `hits_as_rows` and `marked_mixed` give
$$
 \beta X_I X_{b(O)}D_j X(k)v =
 \beta(\partial_{L_j}X_I)X_{b(O)}v+
 \beta X_I(\partial_{L_j}X_{b(O)})v .
$$
Each hit removes a slot with a suffix sign. The surviving $X(k)$ crosses that same suffix, canceling the sign. Equivalently the output term is a left wedge with alternating signs when the new microscopic coordinate sits immediately after $I$, as in Moving lines 90–109. The first term is rooted at actual external slots. It is zero for the empty list.

## 3. Physical frame motion and the part that survives

For $G_e$ on an admitted real path, the plus-plus scalar from reordering is $\operatorname{Tr}(P_+G_e)$. In a paired plus basis the diagonal entries are conjugates by quaternionic reality and imaginary by anti-Hermiticity. `paired_normal` cancels the two scalar contacts and keeps the negative transpose. This uses the full symmetry-preserving block. The other diagonal block is already in mixed order. The off-diagonal blocks give $XX$ and $X^\dagger X^\dagger$, neither removed by the trace argument.

For a simultaneous gauge-frame curve set $g_x(\lambda)=\exp(\lambda A_x)$. The real adjoint action on slot colors has skew matrix $A^c$, diagonal in site and spin. The link tangent is $A_x-\operatorname{Ad}_{U_{xy}} A_y$ in left units. Words lines 197–213 identify the wedge action as $d\Gamma(A^c)$ with the canonical phase. This equality with the total frame derivative holds on the occupied wedge. An off-diagonal projector generator may act differently elsewhere in Fock space.

Take $s$ to include every microscopic slot, $e_i$ the coordinate rows and $k_i=\sum_j A^c_{ij}e_j$. Spin blindness allows the same matrix in the $J_{\rm spin}$-rotated plus basis. There the physical summand grouped by removal $i$ is $\sum_j A^c_{ji} X_jD_i$. Its off-diagonal terms give $+\sum_j A^c_{ij}D_i X_j$ by skewness and the CAR. The diagonal is zero. On minus the order is already $D_i X_j$. `physical_normal` implements exactly these two groupings. The `bareFrame` sum counts each ordinary creation-removal pair once within a chiral block. Mixed-block entries are zero for this frame. In particular the row action is $Gx=\sum_i\phi_i(x)k_i=xA^c$, with no relative chirality sign.

For pullback of rows $b$, let $R$ denote the root action on output tests. A joint frame change sends the column to $R_t B_t R_{\rm fine}^{-1}$ in finite matrix notation. Each transport transforms at both endpoints. On a common record the frames transform simultaneously, the tree gauge fixes roots, and the clipped relative logarithm is conjugated with its replica (Repair lines 127–150 and 174–206, Integrand lines 35–60, Schedule Bands lines 50–59). Wave weights are fixed for this variation. Thus its tangent in row notation is $bR-Gb$. This uses all induced root and later frame changes. A private one-link derivative with fixed later fields does not have this transformation law.

For arbitrary tangents $\dot b,\dot v$ compute
$$
 E_b=\dot b+Gb-bR,\qquad
 w=\dot v-d\Gamma(A^c)v .
$$
`residual_comp` proves $E_{bc}=E_b c+bE_c$ from the product rule. `residual_average` handles common endpoints with fixed path weights. `retained_residual` proves the following equality for the sum of the ket and column contributions, with $I$ held fixed. Here $D_b(h)$ replaces one retained row $b_o$ by $h_o$ at a time in $X_{b(O)}$.
$$
\begin{aligned}
 &\beta X_I X_{b(O)}\dot v +\beta X_I D_b(\dot b)v\\
 &=\beta(\partial_G X_I)X_{b(O)}v
   +\beta X_I D_b(bR)v
   +\beta X_I D_b(E_b)v
   +\beta X_I X_{b(O)}w .
\end{aligned}
$$
With stationary output roots a coordinated pure frame motion leaves the infinitesimal action on the measured rows. It gives zero if that action annihilates every measured row, or after a separately proved cancellation of their total variation. Holding the test coefficients constant alone does not imply this condition. A profile that also rotates must contribute its own product-rule term. If masks are used to choose the site generators, form the entire endpoint difference **after** choosing the site generators. Retaining a single bond of a flat vertex star can give a nonzero linearized plaquette, whereas the full star telescopes to zero.

For a supplied actual link tangent $\alpha_e$ the residual is $\alpha_e-A_x+\operatorname{Ad}_{U_e}A_y$. Tree recursion with fixed root can kill it on tree edges. A remaining non-tree edge in tree gauge reads the derivative of the full based holonomy, including the two tree paths. Crossings and noncontractible cycles still require their own transport data. Identical complete held link arguments entail no link displacement on those arguments. A changed density or changed numerical kernel at those links need not vanish. None of these facts estimates the unmatched physical motion.

## 4. Output graph has a different algebra

Rotation lines 215–217 use $p(x)=a^\dagger((1-H)x)$, $h(r)=a(rH)$ in dual-row notation. Then $\{h(r),p(x)\}=rH(1-H)x=0$, as proved from idempotence in `Output.no_contact`. The ordered bilinear $p_i h_j$ commutes with every word of these projected excitations by two interchanges. `Output.graph_word` proves this without requiring the test word to be even. It makes no statement about a mixed original $X,X^\dagger$ pair.

The range calculation on the reference wedge appears in the [output graph analysis](../Contacts/README.md). The formal calculation concerns the subtraction in the displayed order.
Integrand lines 63–96 give $+\sum_{ij}(Y_z-C_s)_{ij}p_i h_j$ in the exponent, relative to the graph $C_s$ already present. `graph_difference` checks addition back to $Y_z$ coefficientwise. The order $h_jp_i$ would reverse the sign. Here $C_s$ is a graph matrix, distinct from the charge matrix in Words. At bare identity restoration the common graph is zero (Startup lines 238–246). Stationary lines 64–99 concern low Taylor coefficients with the indicated spin qualification. They do not make the moving graph vanish identically. The general incoming Wick table in Determinant lines 124–168 keeps its ordered $M,1-M$ contractions before producing open letters.

## 5. Repair window and useful bounds

Sum over a deterministic set of possible witnesses. The original one-site bound is valid. On the A history a failed microscopic square also forces the joint event at its four distinct vertices, which permits the four-site bound in the [four-vertex refinement](../Contacts/README.md).
Fix the deterministic possible test window $Q_{e,N}$ before sampling the history. For $t_N\le t_{\rm rep}$, `repaired_flag` proves that a changed bond requires a failed test in this window. Assign the corresponding real bad sites with their incident reads. Let $k_N=\max_e|Q_{e,N}|$ for the resulting roster. The singleton price applies to a **prescribed** flag. A randomly selected witness still requires accounting for its possible positions. Schedule Step lines 213–227 and Schedule Bands lines 323–334 allow a changing cap and radius. Joint Variation lines 145–164 describe the delayed first-step sizes. Keep $k_N$ explicit unless the actual required windows are covered by that delay. For example a window radius bounded by $(1+\log\log y)^{1/10}$ gives $k_N\le C(1+\log\log y)^{4/10}$ by four-dimensional counting including fixed incident-site multiplicities.

For a fixed nonnegative residual norm $g_i$ and a signed vector $u_i$ supported by its flag union, suppose $\|u_i\|\le A_i g_i$ with deterministic $A_i\ge0$. On one measure, each prescribed test costs at most $B$ against its own $g_i$. `window_integral` and `repair_sum` prove, with integrability as stated in Lean,
$$
 \int\Big\|\sum_i u_i\Big\|\le k_N B\sum_i A_i .
$$
No independent redraw, differentiated selector or conditional vacuum is used. Take the measure $d\mu/\mathcal Z$ of the actual unnormalized history with its fixed denominator.

The following application is analytic. Joint Variation lines 58–63 specify the trivial-center, four-antiperiodic A history. Its estimates (1),(7) apply at fixed retained $t,d$ and fixed microscopic list size $m$. Put $M=M_{t,N}, y=x_N,\ \rho=e^{-S_N^{3/2}}$, and use the **individual column** bound $R_*=C_{\delta,t}M^{-5/2+\delta}$, $\delta>0$. The deterministic coefficient envelope for $G_e$ follows from Rotation lines 103–120. At order $n$ in the sign series a differentiated stencil has norm bounded by $C(q^n+nq^{n-1})$, $q=511/512$, handling $n=0$ separately. Both endpoints lie within $C(n+1)$ of $e$, giving at most $C(n+1)^8$ pairs. A sufficiently small exponential weight on the sum of the endpoint distances keeps this series summable even with entrywise suprema before summation. The undifferentiated series gives exponential row and column sums, so multiplication by the projector in either order preserves the bound at lower rate.

With $a_e=\sup_H|\alpha'_e(H)|$ for the actual tagged directions under consideration, $A_1=\sum_e a_e,\ A_\infty=\max_e a_e$, each external hit fixes one coefficient index to its actual slot. Summing the other index and then the bond costs at most $C m A_\infty$, by the uniform four-dimensional exponential sum. Each surviving adjoint contributes at most $R_*$. Applying (1) to each residual word and true probe and dropping the distance gains yields the bounds below, up to fixed constants. They apply to the tagged occupied component with the indicated supports.

| Contribution | Bound |
| --- | --- |
| External hits, all sectors | $k_N\rho\,m A_\infty y^{(m+2)\varepsilon}(1+R_*)^2$ |
| Two surviving adjoints | $k_N\rho\,y^{m\varepsilon}R_*^2 A_1$ |
| One surviving adjoint | $k_N\rho\,y^{(m+1)\varepsilon}R_* A_1$ |
| Two $X$'s | $k_N\rho\,y^{(m+2)\varepsilon}A_1$ |

For $O(M^4)$ unit bonds the two-adjoint power is $-1+2\delta$, negative for $\delta<1/2$. The other two powers are $3/2+\delta$ and $4$. Since $y=x_t+(11/(3\pi^2))\log M$, the rare gain beats fixed powers of $y$ but is $M^{-o(1)}$. Even a delayed polylogarithmic window does not make the last two absolute bounds vanish at unit weights. A true estimate for the residual motions or a signed connected cancellation is needed. No extra $a_N^4$ enters a unit microscopic link derivative. The nearest other probe can be the same local failure, so distance to the external list alone gives no missing volume gain.

The remaining work includes actual same-record A/P comparisons, P-specific normalization and prescribed-event bounds where used, changes of weights and columns outside the pure frame direction, and long or unmatched histories. The physical denominator and the selected ordered limits remain unchanged.
