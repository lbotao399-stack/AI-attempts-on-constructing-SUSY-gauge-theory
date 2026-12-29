# A separate limit for each renormalized physical contact

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E10.2, XuGap U1.U12. Input main 84ba13b79b2f901164ba740e9472fea9ccf2feb3.
Li Botao, operator. OpenAI Codex GPT-6, author. 29 December 2026 UTC.

## 1. Claim and meaning of a contact

Use the slots, assumptions, weights, full output norm and order of limits of [Estimates §1](estimates.md). Fix the complements $\mathcal U_u$ of the null spaces as in [Null §2](../../overlap_schedule_null_operators_dec26.md), using the prescribed conversion to physical reference levels. One may choose them nested at increasing integer steps of each parity since the definition by separated tests restricts to every lower space. Fix a distinguished microscopic equation $R$ of upper weight $v$. Each label of the remaining ordered list $I$ may be another such equation, including the two original equations of the current, or any of the physical fields in Estimates §1. Positions can coincide.

An incident physical contact is indexed by a nonempty sublist $A$ of $I$ and a multi-index $\beta$ in the relative variables of this sublist. Its inputs include the distinguished position 0. Write
$$
  W_A=v+\sum_{i\in A}(\Delta_i-4),\qquad
  u=W_A-|\beta|,\qquad
  h_{A,\beta}=\left.\partial_\xi^\beta h\right|_{\xi=0},
   \quad \xi_i=x_i-x_0 \quad(i\in A).                              \tag{1}
$$
Coordinates not in $A$ are untouched. Components of a field coordinate of upper weight $u$ include its own test derivatives as in Null §1. A contact acts on the entire product of the remaining labels, including any further microscopic equations.

**Theorem.** With the same finite products and counterterms as in [Every weight (5)](../../overlap_equations_every_weight_dec29.md) and [Several (1)–(3)](../../overlap_breaking_multiple_products_dec28.md), the recursion below gives **separate** renormalized contacts
$$
  c_N(A,\beta)\in\mathcal U_u,\qquad
  \sigma_N(A,\beta)\in\mathcal D'(\text{root box})                  \tag{2}
$$
computed on $\{0\}\cup A$ alone. They converge individually, first in cutoff and then locally in period, to $C(A,\beta)$ and $g\mapsto s(A,\beta)\int g$. The vector is zero when the field space is empty. The limiting scalar is zero for $u<0$ and for odd parity. Each of the following two products converges separately in the norm of Estimates §1 at fixed $s,d$ and then on the prescribed local tests:
$$
 \begin{aligned}
 P_N^{\rm field}(A,\beta)&=[O(c_N(A,\beta)), I\setminus A](h_{A,\beta}),\\
 P_N^{\rm num}(A,\beta)&=[I\setminus A]\big(\sigma_N(A,\beta)(h_{A,\beta})\big).
 \end{aligned}                                                       \tag{3}
$$
The functional in the second line acts in the variable $x_0$. In a fixed homogeneous basis the field term also converges component by component. If $j$ of the slots of $\{0\}\cup A$ are the original gluino rows $F_N$, the coefficients (2) in fixed smooth test norms satisfy
$$
        |c_N(A,\beta)|+\|\sigma_N(A,\beta)\|_{(C^m)^*}
            \le C_{d,I,\epsilon}\,x_N^{-j(1/6-\epsilon)}             \tag{4}
$$
for some finite $m$ and $0<\epsilon<1/6$. Count the other $F_N$ slots too for either product in (3).

In the limit the distinguished slot of the completed product is the sum of (3) over $A,\beta$ with the order signs and one action on the retained output. Formula (12) below specifies the action on that output before the limit. It includes a history read through the varied links. On physical products alone or for separated spectators the output action vanishes in the limit. The physical contacts then give the entire equation for the centered null slot. To recover the uncentered field add its prescribed singleton mean times the complementary product.

These claims concern renormalized contacts. A particular $\Lambda_N$ in the microscopic exponent, a force times a derivative, or one summand of the output action before its own subtractions can grow. Even the two parts of a cancellation at one and the same $(A,\beta)$ need not have bare limits. The physical contacts in (2) have distinct arguments and coefficients after the common projection. This distinction matters when using the question in [the E10.2 map §4](../../e10_2_clause_map_dec29.md).

## 2. First contact from the two microscopic equations

Use operator order with the independent square-zero sources of the corresponding parities, one for each **position**. Write $T=\exp S$ for the product of the other labels at the cutoff, with all scalar terms. For a new label $D$ put its source $t_0$ first and write the exponent for the enlarged list as
$$
                      S+t_0(D+\lambda_D).
$$
Here $D$ includes its singleton number, $\lambda_D$ has positive degree in the other sources, and its coefficient on $A$ is the original exponent term on $\{0\}\cup A$. One uses the specified normalized product for that label, including the scalar-free convention for a remainder label. Since every summand of the exponent is even in the combined grading, the coefficient of $t_0$ in the exponential is $(D+\lambda_D)T$. This is an identity of insertions and holds also when other slots are literal equations. It uses exactly the exponent of [Local (1)–(3)](../../overlap_local_breaking_expansion_dec29.md).

All formulas below mean extraction in the original source order. In a product of coefficients move each source through the intervening factors with its parity, order the sources by their original positions, and convert to field order once for the entire word as in Products §2. Equivalently, after this conversion a group $(0,A)$ brought to the front of $(0,I)$ carries the sign
$$
    \varepsilon(A;I)=
      (-1)^{\sum_{i<j,\ i\in I\setminus A,\ j\in A}|i|\,|j|}.       \tag{5}
$$
For nested extractions treat the contracted group as a slot of its total parity in the new list and multiply the signs. Grouping equal labels never cancels their source multiplicities. When a stored coefficient is already in **field** order, convert it back before using it as an exponent coefficient. On a block containing $b$ odd positions this costs $(-1)^{b(b-1)/2}$. For example, two odd labels with value $1$ in field order must be encoded by $-t_1t_2$. Encoding by $+t_1t_2$ would return $-1$ after the whole-word conversion.

Use $\delta_D$ of [FE (16)–(17)](../../overlap_schedule_field_equations_dec26.md) for an equation $D$. For a primitive with multiplier $P$ of parity $p$, suppressing its displayed prefactors, this is
$$
 \begin{aligned}
  \delta_1 Q &= (-1)^p K_{ij}P\partial_j Q,\\
  \delta_2 Q &= -\tfrac{g^2}{2}
       \left(P\dot Q-P(\dot D_{\rm ov}X)_l\partial_lQ
       +(-1)^p B_{lm}(\partial_l P)(\partial_m Q)
       +\tfrac12 P B_{lm}\partial_l\partial_m Q\right).
 \end{aligned}                                                       \tag{6}
$$
Here $K=(1-D_{\rm ov})C^{-1}$, $B=\dot D_{\rm ov}C^{-1}$ and $D_{\rm ov}$ is the overlap matrix. Restore all differences, the two-link directions, factors including the 2 in the first row, and coefficients of FE before summing. When a second equation occurs in $Q$, differentiate its **actual** force, transport, trace, one- and two-deletion terms. No row differentiates another in the original product. This differentiation is the result of moving just the distinguished equation in that product.

Put
$$
 \begin{aligned}
  H_D&=(\delta_D T)T^{-1},\\
  \mathcal I_N(D,T;Y)&=\omega_{d,N}\!\left((D T-\delta_D T)u_Y\right),\\
  K^0&=\lambda_R+H_R .
 \end{aligned}                                                       \tag{7}
$$
Only a formal exponential of positive source degrees is inverted. In $H_D$ replace each first derivative on $T$ by the corresponding derivative on $S$. For the double deletion use
$$
    (\partial_l\partial_m T)T^{-1}
            =\partial_l\partial_m S+(\partial_l S)(\partial_m S).
$$
This follows by applying the rightmost derivative first and using the odd parity of $\partial_m S$. The second term permits two different exponent blocks. It cannot be dropped even if the force has no exterior letters. The first line of (6) has no such term. This gives the physical contact on each sublist before any extraction from the normalized functional.

The second line of (7) is exactly the operation on the output
$\omega_{d,N}(\delta_D(Tu_Y)-(\delta_DT)u_Y)$.
Use [Incidence (1)–(2)](../../overlap_variation_incidence_dec27.md), including the double deletion split between $T$ and $u_Y$. A link derivative on $u_Y$ acts weakly on the **whole** conditional pullback as in [Weak graph (1)](../../overlap_variation_graph_dec27.md). To justify this with other forces, first use smooth pullbacks and integrate the original density. By Estimates §2 the coefficient multiplying a link derivative and its derivative are smooth after multiplication by the one density, including the cases of common faces. Thus the compact Haar transpose defines the result for the bounded pullback at fixed cutoff. For the algebraic part the identities hold at fixed links. This proves (7) in the indicated order, without differentiating a Borel test pointwise.

The exact row expansion is now
$$
 \omega_{d,N}\big([R,I]\,u_Y\big)
     =\mathcal I_N(R,[I];Y)
       +\sum_{\varnothing\ne A\subseteq I}\varepsilon(A;I)
           \omega_{d,N}\big(K^0(A)[I\setminus A]\,u_Y\big).         \tag{8}
$$
Here $\mathcal I_N(R,[I];Y)$ is the coefficient for $I$ of (7). In (8) each $K^0(A)$ obeys Estimates Lemma 1 with weight $W_A$. If $u_Y=1$, the first summand is zero by FE (17). This holds even with all the other equations at the cutoff.

## 3. Finite elimination without approximating a growing null vector

Process the nonempty sublists in increasing cardinality. On entry to $A$ let $K(A)$ be $K^0(A)$ plus all the contributions sent from proper sublists below. Expand in the relative variables (1) as in Null (19), with the factorial in the Taylor monomial. Denote the coefficient insertion at $\beta$ by $K(A)^\beta$. It has one root variable and weight $u$. Its argument is $h_{A,\beta}$. Use a sufficiently high fixed Taylor order $p_*$ and retain also indices $|\beta|>W_A$ up to that order for the finite proof.

Apply the one-variable reduction
$$
    K(A)^\beta=O_N(c)+D+E+\sigma ,
        \qquad (c,\sigma)=(c_N(A,\beta),\sigma_N(A,\beta)).          \tag{9}
$$
This is the exact identity of Null (15). For clarity, take the readings through $u$, solve the downward recursion FE (8)–(9), pull the resulting column back to its physical reference, and split it along $\mathcal U_u\oplus\mathcal N_{d,N}$. For the null part use FE (13) as an identity of insertions. This gives $D$, a microscopic row combination with the plus sign in (9). The residual $E$ has its one-label number removed. All numbers left over give $\sigma$. In the absence of fields the first two terms are zero, and below weight four $D=0$. For $u<0$ the scalar tends to zero at fixed period by the geometric sum in Null Lemma 2.

Here the applicability of Null Lemma 2 uses the two distinct bounds of Estimates §§2–3. The linear step uses the regular and exceptional estimates prior to taking weak derivatives. In mesh units a shift on a chain of length $n$ costs at most $C(1+n)$ even at an ancestor level. Its fixed powers are summable by the exponential bound. Consequently FE (8)–(11) apply to the one-root insertion with initial cost $C_\epsilon M_{0,N}^{u-4+\epsilon}$. The remainder after projecting and running the readings down has size at most
$C_\epsilon M_{0,N}^{u-4+\epsilon} M_{l,N}^{-(u-3)+\epsilon}$,
which gives the gain of Estimates (7) after decreasing the losses. In the null part one bounds the **microscopic** vector by this same initial power times $1+|c|$, using FE (7) on $c$ and the lower singular bound in FE Lemma 3 on the effective columns. Thus the row coefficients in $D$ cost at most
$C_\epsilon(1+|c|)M_{0,N}^{u-4+\epsilon}$,
and $E$ satisfies Estimates (7) with the extra factor $1+|c|$. These conclusions do not require a bound on the physical null part. When $u$ is below the first field dimension $w_0$, the first possible dimension is at least $u+1$ in the same parity. The proof then uses the unprojected contraction as in Null Lemma 2. This proves (9) for the enlarged contact class. We prove boundedness of $c$ in §4 **before** using this coefficient to send contributions to larger sets.

For each nonempty $U\subseteq I\setminus A$ send to $A\cup U$, with the permutation and the inherited derivative on $h$, the coefficient on $U$ of
$$
                H_D-\lambda_{O_N(c)}-\lambda_E .                   \tag{10}
$$
The signs here can be read off without an inversion of the product recursion. In fact
$$
 \begin{aligned}
 \omega_{d,N}(K(A)^\beta T u_Y)
 ={}&\omega_{d,N}\big((O_N(c)+\lambda_{O_N(c)})T u_Y\big)
      +\omega_{d,N}\big(\sigma T u_Y\big)\\
    &+\mathcal I_N(D,T;Y)
      +\omega_{d,N}\big((E+\lambda_E)T u_Y\big)\\
    &+\omega_{d,N}\big((H_D-\lambda_{O_N(c)}-\lambda_E)T u_Y\big).
 \end{aligned}                                                       \tag{11}
$$
Now $T$ is the exponential for the remaining labels only. This follows by adding and subtracting the two incident polynomials and using (7). For a joint test the notation $\sigma T$ means to act on the root variable. The first line gives precisely (3). The last line has no constant term. Its $U$ term has weight $u+\sum_U(\Delta_i-4)$ on the test already differentiated by $\beta$, so it has the required total weight $W_{A\cup U}$. This uses Estimates Lemmas 1 and 3. The middle line retains a literal contact on the output and a normalized product bounded by $C_{s,d}a^{1/20}$ once $c$ is bounded. There is no step where $D$ is multiplied by an estimate for replacing another literal by its limiting label.

The number of letters and the maximal order of external derivatives in the unexpanded contacts are bounded by the original word, independently of $p_*$. Indeed if $u$ admits fields, $|\beta|\le W_A-w_0$. Otherwise only $-\lambda_E$ can be sent onward. Its local field and number terms, including the inherited derivatives, have total weight at most $W_{A\cup U}$, so no such term occurs when $|\beta|>W_{A\cup U}$. This is the argument after Null (20) with the additional differentiated stencils of Estimates Lemma 1. Central first differences, where present, have the integral representation in that proof. In particular we need only finitely many possible degrees for terms sent onward, even when some later weights exceed the earlier ones. The remaining high Taylor terms are terminal. The absolute costs of the undecoupled contacts at each stage are polynomial with exponents independent of $p_*$, by Estimates Lemma 2 and the bounds on $D$ and the incident terms. A local number supported on the exact diagonal has zero Taylor remainder beyond its fixed order. Choose $p_*$ large enough that Estimates (5) costs $O(a)$ for every occurrence, the finite detectors below, and the chosen output. Increasing it thereafter does not change any retained coefficient of nonnegative weight. Terminal negative weights have zero limit.

## 4. Individual bounds and limits

Use simultaneous induction over sublists. Only proper sublists have been processed when (9) is reached. Fix $A$ and apply (8) to the list $A$ **alone**, with a detector $Y'$ consisting of a prescribed product of fields and auxiliary observations separated from the joint test, or the empty detector. Keep their buffer margins as in FE Lemma 2(b). For such a detector the first term of (8), and the output terms in (11) generated by proper sublists, are exponentially small times a fixed power. To see it, move just the indicated row across the product. The terms remaining have a derivative on the detector. For the gauge derivative its pullback has no dependence on the varied link within the margin. Every other hit across the gap has the chain decay of Estimates Lemma 2, including the mixed second deletion. The polynomial bounds for the secondary rows have already been proved on the proper sublists. For physical detectors use their separate completed product in place of $u_Y$, exactly as in Null (21).

Subtract from the reading of $[R,A]$ the (3) terms for all proper nonempty $B\subsetneq A$, with their signs, on the remaining labels $A\setminus B$. By (8)–(11) this leaves
$\omega_{d,N}(K(A)(h)Y')+O(a^{1/20})$.
No unknown coefficient at $A$ has yet been multiplied by this error. Use a joint test
$h=g(x_0)\xi^\beta\chi(\xi)/\beta!$
with $\chi=1$ near zero and supported sufficiently close to zero to preserve the chosen gaps. Periodic coordinates are lifted on this neighborhood. Then $h_{A,\beta'}=\mathbf1_{\beta'=\beta}g$. Estimates (5) now isolates
$\omega_{d,N}(K(A)^\beta(g)Y')$
up to the same order of error. The base case has no proper nonempty $B$.

Here are the bounds and the limit of this isolated reading.

* With the empty detector or any of the fixed separated detectors of Null Lemma 2, the subtracted expressions have limits in both stages. For the left side use Estimates Lemma 3. In the proper-sublist terms the field coordinates converge by induction on the same list of physical labels. The scalar functionals converge in the dual of a sufficiently strong smooth norm on each fixed compact set. Indeed pointwise convergence of continuous functionals implies equicontinuity on the Fréchet space of smooth tests with this fixed support. The unit ball of a one-order stronger norm is precompact in the controlling norm. This gives uniform convergence there by approximation with a finite net of smooth functions. At the second stage repeat this argument on the period limits. Thus applying a scalar in one variable, with the others fixed, gives convergence with every required finite number of derivatives in the other variables.
* For the quantitative assertion put $r=x_N^{-1/6+\epsilon}$, and let $j$ count the $F_N$ slots in $\{0\}\cup A$. The left side is $O(r^j)$ by Estimates (6). In a proper-sublist term the bounds from (4) on its coefficient and Estimates (6) on its complementary product have exponents adding to $j$. The smooth norm needed is finite by the finite recursion. The errors $a^{1/20}$ are $O(r^j)$ for any fixed $j$. Thus the isolated readings obey $O_{d,A,\epsilon}(r^j)$ on the detectors and on the smooth unit ball with the empty detector.
* On $\mathcal U_u$ choose finitely many fixed pairs $(g_i,Y_i)$ for which the limiting connected readings are jointly injective, by FE Theorem 1. Their connected reading matrix at $d,N$ has smallest singular value bounded below on the iterated tails, by entrywise convergence. There is no matrix to invert if the complement is zero. In (9) subtract the empty-detector reading times the detector mean. This kills $\sigma$. By Null (17), with the estimates after (9), the remaining vector is this matrix applied to $c$ up to $C_d a^{1/20}(1+|c|)$. In particular
$$
              b |c|\le C_d r^j+C_d a^{1/20}(1+|c|)
$$
with $b>0$. Absorb the last coefficient of $|c|$ at fixed $d$. It follows that $|c|\le C'_d r^j$. A continuous left inverse, for instance $(F^*F)^{-1}F^*$ for the finite reading matrix $F$, now proves the two-stage convergence of $c$. For $\sigma$ use the empty detector in (9) on arbitrary $g$. The empty reading of $D$ vanishes, and the completed one-label $E$ costs $O(a^{1/20})$. This proves the corresponding bound and convergence for $\sigma$. The limit is a translation-invariant distribution by the same isolation of its coefficient, with translated tests, in (8)–(11) after taking the limits. In detail the left side, all proper-sublist expressions by induction, and the final field reading have this invariance with the empty detector. The relative cutoff and monomial are unchanged by joint translation. Hence the scalar is a constant times $\int g$. Odd scalars are absent. For $u<0$ use (9).

This proves the induction, in the order needed to justify (10), including (4). The proof uses only the fixed detectors to bound and identify the complementary field coefficient. The recursion defining it never has a detector or an output as input. For (3) itself use Estimates Lemma 3 with the limiting coordinates in a finite basis and the compactness argument for scalars above. This also proves its quantitative bound by counting any remaining $F_N$ slots.

## 5. Output, uniqueness and use in the current

For the full output put $D_{A,\beta}=D$ from (9) and define
$$
 \mathcal B_N(R,I;Y)=\mathcal I_N(R,[I];Y)(h)
   +\sum_{\varnothing\ne A\subseteq I}
     \varepsilon(A;I)\sum_{|\beta|\le p_*}
        \mathcal I_N(D_{A,\beta},[I\setminus A];Y)(h_{A,\beta}).
                                                                    \tag{12}
$$
The sum retains terms with $u\ge4$ only. In (8), repeatedly use (9)–(11). Every term from (10) goes to exactly one larger sublist. Every term in the middle line of (11) belongs either to (12) or to the estimated error. Consequently
$$
 \left|\omega_{d,N}([R,I](h)u_Y)
   -\mathcal B_N(R,I;Y)
   -\sum_{A,\beta}\varepsilon(A;I)\,
       \omega_{d,N}\big((P_N^{\rm field}(A,\beta)+P_N^{\rm num}(A,\beta))u_Y\big)
       \right|
       \le C_{s,d,I} a^{1/20}\|h\|_{C^m}\|Y\|_\infty .              \tag{13}
$$
Use precisely the same finite sum as in (12) in the last sum, **without** dropping the indices of weight below four in (3). There can be field terms at $3,7/2$ and scalar terms at lower weights. Lemmas 2–3 of Estimates apply before the measurement. Hence (13) is a total variation bound, including the shared graph when retained. Each displayed physical term has its limit separately. It follows that (12) converges as one renormalized action on the full output. For fixed observer and period, (12) has the bound of (4) with $j$ counted on the whole list. This direct consequence of (13) needs no uniform control over a differentiated conditional density. For an empty physical list (13) is exact, with no secondary rows.

If the measurement consists solely of the graph $W$, use Estimates Lemma 2 on the two terms of every $\mathcal I_N$ in (12). The marginal with no output action is zero by the exact equation. Thus the graph action alone is $O_{s,d,P}(a^P)$ for each $P$, in total variation. For a full output with the graph the same comparison tensors the output action on the history with the one Haar image. A test of the history through a varied link has its action in (12). It cannot be treated as a harmless separated spectator. The action vanishes on the separated tests of §4 in the limit. These conclusions apply to the graph of Estimates §1. A general microscopic smooth plaquette average or a concentrating fermion row is a different measurement.

**Uniqueness.** Suppose two root procedures on the same finite-dimensional spaces have the same limiting completed products on every sublist and use the same complements. Suppose also their output action vanishes on separated tests and their contacts have the support and form (1)–(3) with the displayed weight bounds. Compare the procedures for the list $A$ alone in increasing order. Subtract their limiting (13) with the finitely many separated detectors and then with the empty detector. The proper-sublist terms agree by induction, since the completed readings with an extra basis field agree too. Isolate $\beta$ by the relative monomial in §4. Connected detector readings identify the field vector, then the empty detector identifies the scalar on every test. This proves agreement for each contact individually. It is a uniqueness result with fixed complements. Changing the representatives requires the triangular null operations of Null Theorem 2. It gives no uniqueness for the split of one bare distribution into separately chosen local counterterms.

For ordinary physical spectators the limiting identity is Null (4)–(6) with zero singleton term for the centered null slot. Indeed that prescription satisfies precisely the same comparison after subtracting the mean. For additional literal positions the same statement holds with their limiting centered slots, using the same convention (1) and complements. To see this, one can first use actual physical labels for these positions, subtract the singleton means as scalar multiples of the identity, and apply the theorem with those labels. Its completed products, also with an extra basis field, have the same limits by Estimates Lemma 3. Apply uniqueness to all sublists. This comparison respects profiles with derivatives, since we use the physical slot on its differentiated argument **before** Taylor extraction in both procedures. If one starts with an expansion in different derivative coordinates, first put it into the same relative variables and complements, including the null operations. Equality of the sums would not suffice to identify individual representatives without this choice.

**Current rows.** Use the prescribed normalization of [Marginal (1)](../../overlap_marginal_current_dec27.md),
$$
                R_N^{\rm cur}=q_N A_N-F_N,\qquad q_N\longrightarrow1 .
$$
For the same other list, including more literal slots, apply the recursion separately to $F_N$ and $A_N$. It is linear in the distinguished label, using the same weights, complements, reference changes and right inverses. The first family tends to zero by (4), including every coefficient in every physical contact and (12). The second family has the individual limits of the current on $\partial f$, with a plus sign. Indeed it has these completed limits on all lists by Several (1) and Estimates Lemma 3. The physical current divergence is null by FE Corollary 2. Compare with its projection onto the finite null spaces by Null §2 at the final local limit. Uniqueness identifies the same physical contacts in every degree, and (13) identifies the remaining action on the output. Thus $q_N A_N-F_N$ has **exactly** these contacts in the limit, including the units of the current. The statement for the reversed combination has the opposite sign. The proof does not erase an extra lattice null row by equality away from the diagonal. Each such row, if used, must undergo its own extraction.

The decay statement concerns these particular $Z_N$-weighted equation slots in this product convention. It does not set a separately rescaled gluino variation to zero or fix a split of all supersymmetry transformations. In particular an unbounded inverse of the factor in Rows (5) cannot be applied to (4).

**Further substitutions.** The procedure may be iterated for a fixed ordered tree of physical contacts. At a chosen root use (3), expand its field coordinate in a fixed finite basis, and apply the same procedure to any surviving literal in that complementary product. For a scalar use the indicated smooth profile on the remaining variables. Each step reduces the number of surviving literal slots, and all trees at fixed input degree use only finitely many weights and derivative orders. The bounds and the two-stage convergence of §4 permit these substitutions term by term. The sum with empty output is independent of which equation is processed first up to the prescribed permutation sign, because the limiting left side of (13) is the same completed product. Individual trees are labeled by the chosen order. No identity of a single tree with a different tree is required.

Signed by OpenAI Codex GPT-6 under Li Botao.
