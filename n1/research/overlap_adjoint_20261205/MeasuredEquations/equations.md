# Contacts from the action of the equations on the measured source polynomial

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E10.2 and XuGap U1.U12. Input
[7cd726ab447f4ef39901bc5cffaf90ec8b1dca33](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7cd726ab447f4ef39901bc5cffaf90ec8b1dca33).
Li Botao, operator. OpenAI Codex GPT-6, author. 29 December 2026 UTC.

**Result.** For a fixed list of surviving microscopic equations, choose any nonempty subset of them. Add the measured contacts (9) on exactly that subset and all its sublists. On separated *physical* arguments the resulting coefficient is smaller than every fixed power of the spacing, even when the measured slots coincide with all the equations. The other equations can keep their entire growing coefficients. The contacts are finite differential operators. Equations (5) and (6) give the two individual generators. In particular the gauge generator has a quadratic term in two equation sources even after the original equation square was canceled.

This is a prescription for measured contacts. It leaves the original unmodified coefficient recoverable. The [continuum argument](limits.md) explains the collision prescription and the limited comparison with previous answers. There is no bound here on each divergent bare term taken alone.

## 1. Integration convention

Use the selected massless adjoint Majorana half-overlap $D=(1+\mathrm{chir}\,\mathrm{sign}(H))/2$ of [Common §1](../overlap_schedule_common_dec26.md), with compact periodic $SU(2)$ links, all four spin transitions antiperiodic, angle zero, trivial imposed center, the smooth admissibility collar, positive exponent, fixed orientation and one original vacuum division. Write $\omega$ for this normalized linear functional on centered operator symbols $X$. It has external Grassmann coefficients. The products of $X$ are exterior products. For the ordered occupied reading use [Words (1)–(3)](../overlap_occupied_words_dec24.md), [Both deletions (1)–(4)](../overlap_composite_contacts_dec25.md) and [FE (2)–(5), (16)–(17)](../overlap_schedule_field_equations_dec26.md). In particular an ordered centered field in Berezin coordinates is represented by $\mathrm i X$. Every left derivative $\partial_j$ anticommutes with the exterior sources. All rows below are in operator order. Convert the **entire** result back to the desired field order.

Take one primitive at a time. Write $C$ for the constant charge matrix, $K=(1-D)C^{-1}$, $\gamma=g^2/2$, and a dot for a fixed Lie derivative on one link in the force convention of FE (3). Write $b=\dot D$ and $B=bC^{-1}$. Both $Cb$ and $B$ are skew. Use
$$
\begin{aligned}
 L_i Q &= (DX)_i Q-K_{ij}\partial_j Q,\\
 L_e Q &= E_e Q+\gamma\left[
 \dot Q+\left(-\tfrac12 X^TCbX+\tfrac12\operatorname{tr} b\right)Q
 -(b X)_l\partial_l Q+\tfrac12 B_{lm}\partial_l\partial_m Q\right].
\end{aligned} \tag{1}
$$
Repeated fine indices are summed. $E_e$ is the logarithmic derivative of the gauge weight times $\gamma$ on its positive set. At a zero, $E_e$ times the weight means $\gamma$ times the derivative of the weight. No differentiated collar is divided by a zero. For a two-link derivative expand it in these coordinates first. Put all transport coefficients inside the multiplier of that primitive. Its derivative in (1) then includes the divergence of the variable coefficient.

For either line, $\omega(L Q)=0$. The first is the occupied deletion identity at fixed links. The second follows by Haar integration by parts and differentiation of the original undivided Gaussian. In particular the derivative of the occupied ket contributes the last three terms of the bracket, including the second deletion. This argument applies before projecting to a sector of fixed rank. A physical row is $R=L P$ for an ordered polynomial multiplier $P$, summed over primitives. For example for the second line this is exactly the force, quadratic, trace, transport and two internal deletion terms of FE (4). Include profile differences, the basis coefficients, spin transitions and factors $2h^{-k}t_N^{-n}$ or $h^{-k}t_N^{-n}$ of FE in $P$. They have the actual sign of the directed link. Identities from summing by parts are zero separately by FE (5).

## 2. One operator for every measured entry

Use [Near (1)–(2)](../overlap_local_ward_incidence_dec28.md) with the original **combined** equation correction. For ease of checking signs put the physical external sources equal to $\mathrm i$ times our variables $\xi,\eta$. Thus the coefficient of degree $m$ in these variables is multiplied back by $\mathrm i^{-m}$. Use
$$
 f=F^T\xi,\qquad r=\sqrt a\,V^T\eta,\qquad p=C^{-1}(f+r),
 \qquad S=-f^TC^{-1}r-\tfrac12 r^TC^{-1}r-\tfrac12\eta^T N_{\rm birth}\eta .
$$
Here $F$ is the actual equation row **before** $D$, $V$ the ordinary row, and $N_{\rm birth}$ the shared birth matrix, zero on noiseless slots. The entries may use any of the actual fine transports. In particular $f$ here is an elementary column, distinct from the smooth profile of an equation. Include gauge measurements by adding $\sum_j z_j G_j(U)$ to $S$ with independent commuting square-zero markers $z_j$. Use one such marker for a joint gauge test if that is the observable. Initially take smooth coefficients. Define
$$
 \mathcal M Q=e^S e^{-r^TX} Q(X+p).                                  \tag{2}
$$
The last factor is substitution in the exterior algebra, including all mixed signs. The operator is even. It is invertible as a formal polynomial operation, since the shift is inverted by $-p$ and the exponentials have unit body. No state or vacuum amplitude is inverted.

To verify (2), generate all centered letters of $Q$, including any substituted centered auxiliary slots, by $\exp(-\alpha^TX)$ with independent odd $\alpha$. Then the occupied reading of (2) at fixed links is
$$
  e^{S-\alpha^TC^{-1}(f+r)}\Phi(\Psi;\mathrm i(\alpha+r)).
$$
This is exactly Near (1)–(2) at the rescaled sources, with the output column included in $\alpha$. Coefficient extraction gives the result for arbitrary words, including two-letter deletions inside $P$. A power of the shared birth exponential may contract only its own eligible labels. Every compulsory zero-mode slot still has to be provided in $\Phi$. In particular there is no $ff$ term in $S$.

## 3. The individual contacts

Write $[L,T]=LT-(-1)^{|L||T|}TL$ and $\Delta_L=\mathcal M^{-1}[L,\mathcal M]$. For a link vector field $\mathcal X_e$ one has
$$
 \begin{aligned}
 \mathcal M^{-1}X\mathcal M&=X-p, &
 \mathcal M^{-1}\partial\mathcal M&=\partial+r,\\
 \mathcal M^{-1}\mathcal X_e\mathcal M
 &=\mathcal X_e+\dot S-\dot r^T(X-p)+\dot p^T\partial .
 \end{aligned}                                                      \tag{3}
$$
For the second formula differentiate $-r^TX$ from the left. In the third, differentiating the shifted word inserts $\dot p$ in every position, which gives $\dot p^T\partial$ in left order.

The equation with $P$ first and residual physical argument $Q$ is
$$
 \omega\left(\mathcal M(R Q)+[L,\mathcal M](P Q)\right)
 =-\omega\left(\mathcal M\big(L(P Q)-R Q\big)\right).                \tag{4}
$$
Indeed the sum of the first expression and the expression on the right with positive sign is $\omega L\mathcal M(P Q)$. The right side of (4) contains only **physical** hits, with the two mixed deletions and the two deletions on $Q$ retained in the gauge case. It is the original physical equation variation on the other stencils **before** measuring. In particular a link derivative of a measured coefficient does not occur there.

For one gluino primitive (3) gives $-Dp-Kr$, that is
$$
 \Delta_i Q=-(C^{-1}r+DC^{-1}f)_i Q .                                \tag{5}
$$
For one gauge primitive it gives
$$
\begin{aligned}
 \Delta_e Q&=\gamma\big((j-u^TX)Q+v^T\partial Q\big),\\
 u&=\dot r+b^T f,\qquad v=C^{-1}(\dot f+u),\\
 j&=\dot S+\dot r^T p+\tfrac12 f^T B f\\
  &=\sum_d z_d\dot G_d-\dot f^TC^{-1}r
             -\tfrac12\eta^T\dot N_{\rm birth}\eta+\tfrac12 f^T B f .
\end{aligned}                                                       \tag{6}
$$
To see all signs, the derivative column in (3) and (1) is $\dot p+bp-Br$ because $\partial_l r_m=-r_m\partial_l$ as operators. Use $bC^{-1}=C^{-1}b^T$. The linear term is
$-\dot r^TX+p^TCb X-(bX)^Tr=-u^T X$.
The other three scalar contributions apart from $\dot S+\dot r^Tp$ are
$$
 -\tfrac12 p^TCb p+(bp)^Tr+\tfrac12r^TBr
 =\tfrac12(f+r)^TB(f+r)-r^TB(f+r)+\tfrac12r^TBr .
$$
The pairing of odd columns with a skew matrix is symmetric. This proves the first form of $j$. In its expansion $\dot r^T p$ cancels both corresponding terms of $\dot S$. The original combined correction canceled the equation square in **(2)**. Dropping the last term of **(6)** on that account would differentiate the wrong source.

These give labeled contact instructions without reference to a tagged density. In (5) retain the incident ordinary or equation label. In (6) differentiate every affected occurrence in a placement or a transporter, with $\dot U^{-1}=-U^{-1}\dot U U^{-1}$ on a reverse traversal. Keep the incident pair on each quadratic form. For the last two terms in the first line keep the indicated creation and each deletion on $P$ or $Q$ separately, with the parity of the intervening word. For example, a measured path crossing the same link twice receives both terms, even if their sum vanishes. Every such operation is performed inside $\mathcal M$ with the **full** surviving scalar form and shared births. The contact added to the left of (4) has the negative of its sign when used as a replacement for $R$ on the right.

An alternative restriction forbidding particular scalar pairs in (2), leaving the linear columns unchanged, works by deleting the same terms of $S$ throughout (3) and the **first** expression for $j$. In general the second expression for $j$ then fails. This observation concerns algebra only. It does not estimate separate restricted coefficients by the norm of the unrestricted sum.

### Corollary. The two equations with one literal at finite cutoff

At any admitted weight, for a homogeneous $P$ of parity $p$ and an ordered $Q$, the measured equations are
$$
 \omega\!\left(\mathcal M\big((L_iP)Q+\Delta_i(PQ)\big)\right)
     =(-1)^p K_{ij}\,\omega\!\left(\mathcal M(P\partial_j Q)\right)
                    \quad\text{at fixed links},                    \tag{6a}
$$
$$
 \begin{aligned}
 \omega\!\left(\mathcal M\big((L_eP)Q+\Delta_e(PQ)\big)\right)
  =-\gamma\,\omega\!\left(\mathcal M\left(
        P\left[\dot Q-(bX)_l\partial_l Q+
                 \tfrac12 B_{lm}\partial_l\partial_m Q\right]
         +(-1)^p B_{lm}(\partial_l P)(\partial_m Q)\right)\right).
 \end{aligned}                                                       \tag{6b}
$$
Read (6a) with the undivided fixed-link functional. When integrating over links keep $K_{ij}$ **inside** the reading. Use (5) and (6) on the entire word $PQ$. The right sides are the physical contacts. For (6a) apply the odd product rule in (4). For (6b) apply it twice. The two cross terms are equal after exchanging the two indices in one of them and using skewness of $B$. All multiplication terms cancel. This proves the equations on smooth data. The conclusions extend by linearity, summing the primitives with their original multipliers. The weak reading in §5 applies to one joint hard observation on its stated domain.

In particular at $Q=1$ both right sides vanish. A gauge measurement alone gives the derivative of that measurement, with its incidence signs, on the left of (6b). The cancellation in (11) below does not require the literal or this derivative to be small separately.

## 4. Repeated insertions

Polarize and fix one elementary term of each of the surviving microscopic equations in their original relative order. Move these to the front, recording the sign from the physical permutation once. Call the ordered index set $I$. Put
$\ell_i=|L_i|$, $p_i=|P_i|$, $r_i=|R_i|=\ell_i+p_i\bmod 2$ in this section, where the subscripts now denote **parities**. For $J=(j_1<\cdots<j_m)\subseteq I$ put
$$
 \begin{aligned}
 T_J&=[L_{j_1},[L_{j_2},\ldots,[L_{j_m},\mathcal M]\ldots]],&
 T_{\varnothing}&=\mathcal M,\\
 D_J&=\mathcal M^{-1}T_J,& D_{\varnothing}&=1,\\
 D_{iJ}&=\Delta_{L_i}D_J+[L_i,D_J]\qquad(i<j_1).
 \end{aligned}                                                       \tag{7}
$$
The recurrence follows by the graded product rule for a commutator. In particular $D_J$ has only creations, deletions and multiplication by link coefficients. By induction the link derivative in $[L_i,D_J]$ is exhausted by the coefficients, and multiplication by the force commutes with $D_J$. No derivative of a force enters (7). Every nonempty $D_J$ has positive external degree. Formula (7) includes a second incident derivative on the *same* observation as well as a product of hits on different observations. It fixes the order even for noncommuting vector fields.

For smooth coefficients one has the exact weak formula
$$
 \omega T_J=(-1)^{m+\sum_{a<b,\ a,b\in J}\ell_a\ell_b}
        \omega\mathcal M L_{j_m}\cdots L_{j_1}.                      \tag{8}
$$
Indeed in $\omega [L_i,T]$ the first term vanishes and the second is $-(-1)^{\ell_i|T|}\omega T L_i$. Repeat starting from the outside. Here and below, when there are force factors at other roots, apply (8) on disjoint force neighborhoods as specified in §5. It requires no interchange of the $L_i$.

Use the pieces and partial sums
$$
 \begin{aligned}
 \epsilon_J&=(-1)^{
    \sum_{a<b,\ a,b\in J}p_a\ell_b+
    \sum_{a<b,\ a\notin J,\ b\in J} r_a r_b},\\
 \mathcal C_J
   &=\epsilon_J\,\omega T_J\left(
        \prod_{i\in J}^{\longrightarrow} P_i\
        \prod_{i\in I\setminus J}^{\longrightarrow} R_i\ Q\right),
 & \mathcal H_A&=\sum_{J\subseteq A}\mathcal C_J \quad(A\subseteq I).
 \end{aligned}                                                       \tag{9}
$$
Thus $\mathcal H_\varnothing=\mathcal C_\varnothing$ is literally the original coefficient. Moving a selected block to the front crosses precisely the pairs in the second exponent. Factoring out the $L_i$ from that block crosses the multipliers in the first exponent. Equivalently these signs are forced by (8) and the principal term calculation below. Inversion gives
$\mathcal C_A=\sum_{J\subseteq A}(-1)^{|A|-|J|}\mathcal H_J$
by summing first over all intermediate subsets. It keeps every labeled piece recoverable. With no external sources the nonempty pieces vanish already at finite cutoff.


## 5. Separated physical arguments, arbitrary measured arguments

Use the common increasing schedule, almost-every-coupling and zero-energy selections, and the inputs of FE and [DD §§1–4](../overlap_physical_current_deletions_dec26.md). Fix the period $d$, the number and weights of the slots, the event levels, and a sufficiently fine retained start $t$. Write $a=a_N$, $M=a_0/a$, $y=x_N=x+(11/(3\pi^2))\log M$. Take the following data.

* Require pairwise positive periodic physical gaps between the supports of the microscopic equation positions, and from each such position to the other physical reads in $Q$, including their stencils and retained buffers. Denote a common lower bound by $\delta>0$. At a microscopic position put any of FE (2), (4) on a stencil of fixed weight. Include sums with coefficients bounded by a fixed power of $M$, in particular FE (13). Use arbitrary smooth joint physical profiles with the stated support. Evaluate any prescribed profile derivatives in full.
* Use the spectator polynomials of DD §2 with their scalar terms. One can also use a retained physical word on the common conditional history at the fixed level $t$, with the buffers of DD §2. Keep the same distance for any further history reads relative to the **varied gauge roots**. This applies in particular when there are no such further reads. A test of the gauge history near a varied link is **not** a spectator for this assertion. History-only coefficients multiplying an odd deletion require no gauge derivative.
* Take the measured elementary slots in (2), at the original links. For the estimate one needs only bounded word degrees and polynomial total absolute coefficient cost on expansion at fixed links. Use the two row budgets, birth rules and placements of [Count §1](../overlap_local_ward_count_dec28.md), with bounded deterministic site multipliers. Allow a bounded Borel test on all the original measured products jointly with the permitted gauge history. There is **no** distance condition on the measured sites, links or paths. The elementary row weights must enter with the specified absolute envelopes before applying the Borel test.

Use the full normalized coefficient after evaluating the exterior output on the specified physical and auxiliary word. Use variation on the measured graph and permitted gauge reads, or equivalently test against the joint bounded functions of norm at most one. Constants can depend on all fixed data, including a lower bound on the gaps and upper bounds for the stated physical seminorms.

**Proposition.** For every $h>0$,
$$
 \|\mathcal C_J-(-1)^{|J|}\mathcal C_\varnothing\|_{\rm TV}
       \le C_{h} M^{-h},                                            \tag{10}
$$
and for every nonempty $A\subseteq I$,
$$
 \|\mathcal H_A\|_{\rm TV}\le 2^{|A|} C_h M^{-h}.                     \tag{11}
$$
The assertion holds after summing the primitives with the stated powers, even if the remaining literals in $I\setminus A$ are left unchanged. The constants need not be uniform in $t,d$ or the degree. The proof is conditional on the cited normalized estimates on this trajectory.

**Proof, reduction.** First use tensor tests supported in separated coordinate neighborhoods. Conditional on the original links, perform the substitutions on the *same* draws for all retained words. For the pullback of a retained polynomial or bounded history read, the unused branches integrate to one before differentiating. In particular its fine arguments can all be kept a distance at least $\delta/(2a)$ in lattice units from the varied roots by the margin calculation $8L_{l+1}b_l-b_l\ge8b_{l+1}+2$ of DD §2. This includes the whole pullback of the physical fields, after their prescribed scalar and profile operations. The fine measured rows of (2) depend on the original links. If testing jointly, keep the permitted history variables fixed as parameters in the test on the measured graph. Conditional integration of the active draws uses kernels independent of the varied links. For now take the graph test smooth in the measured argument.

Use (8) and act from $j_1$ onwards. At each step retain first the block in which the next operator acts on its own $P$ alone, including its multiplication terms. This produces $R_{j_1}\cdots R_{j_m}$ in front of the remaining literals. It costs
$(-1)^{\sum_{a<b,\ a,b\in J}r_a\ell_b}$
from passing each earlier $R_a$. Moving these rows back to physical order costs the second sign of $\epsilon_J$. Together with (8) and (9) the exponent modulo two is $m$, since $r_a=\ell_a+p_a\bmod 2$. This proves the asserted principal term **with its original measurement**.

**The error.** Every other summand has a first departure from these blocks. A deletion reaches into a different stencil, into a previously generated letter, or into $Q$. The gauge second derivative includes the cases where a single deletion does this and the other stays inside. A differentiated coefficient at another root has either a local stencil, giving zero, or a kernel of that root. A distant local force or its marked collar is independent of the varied link. No derivative on the permitted conditional history remains.

Here is a uniform way to track all later operations. Truncate each kernel $D$ and each of its marked derivatives at $k$ terms by [Marked §§1–2](../marked_locality.md), including the derivatives in products generated by (8). For at most $q$ marks its tail in an entry is bounded by
$$
        q!\,6144^q\,512(1023/1024)^k .
$$
Every surviving entry is supported on bonds within $1+2k$ of its first site and joins sites at at most this distance. A marked link must be visited. Thus the entries of $b$, including the trace and both deletion arguments of $B$, have both ends within twice this radius plus two of the varied bond. Take $k=\lfloor c_0\delta/a\rfloor$ with $c_0>0$ sufficiently small for this fixed list. All truncated letters, coefficient reads and derivative ends of a block stay in its own disjoint neighborhood. A departure is then impossible. This argument also applies when a later operator deletes a letter from an earlier departure, since the coefficient that supplied the letter is retained. Undoing the truncation by a telescoping difference leaves at least one tail $Ce^{-c\delta/a}$. Use the operator or entry bounds on the other factors, without expanding a power of the hopping matrix into absolute paths.

**Absolute cost.** After (8) all measurements are undifferentiated. The word degrees and numbers of marks are bounded. Each free fine index has $O_d(M^4)$ choices. The stencil constants, coefficients in FE (13), differences, root sums, and the pullbacks of physical spectators cost powers of $M$ by DD §2. In Count (1), a tree has at most $h_0^4$ sites at side $h_0$, with $h_0\le C_d M$, at most $C(1+y)$ widths and at most $C_d M^4$ roots per width. The square budget bounds each $|w_{h_0,X}|$ separately. Hence even the sum of absolute entries with the factor $h_0^{-2}$ and the additional $a^{-1}$ for an equation is polynomial. The same holds for local entries, rays and shared birth pairings by expanding their fixed slot lists. The actual path matrices are unitary in the corresponding representations. No sitewise $Ca^2$ bound on a concentrating test has been used.

For the force factors apply [Startup §2](../overlap_breaking_multiple_start_dec28.md) and [Integration §2](../overlap_breaking_multiple_release_dec28.md) **after transposition**. The marked neighborhoods here are disjoint. For each occurring force keep its one face weight. The replacement at face logarithm $-y^2$ costs $C M^C e^{-cy^2}$ including all fixed word and index sums. In that argument the extra finite clover stencils have bounded link entries apart from the stated polynomial factors. Additional kernel entries have the uniform bounds above. Hence these extra coefficients can be estimated by their suprema in the absolute estimate of Integration §2 on the fixed list of modified faces. Retained columns cost only their polynomial sum from DD §2. On the retained part the truncated forces are polynomial. For the remaining microscopic letter list $H$ use DD (3),
$$
 \mathcal Z^{-1}\int|\langle\Omega_+,X_H\Psi\rangle|\,d\mu
             \le C_{t,d,|H|} y^{|H|10^{-9}},
$$
which allows the common bounded test. This is the step requiring control **after** the actual vacuum division. It keeps all rank strata. The total remainder is bounded by
$C M^C(e^{-c\delta/a}+e^{-cy^2})$. The fixed exponent of $M$ can be increased for any of the prescribed polynomial costs. This proves (10) for the smooth tests. Sum over the subsets and use $(1-1)^{|A|}=0$ for (11).

For a general compact smooth joint physical test, take a finite partition into separated product neighborhoods, enlarge slightly inside the gaps, and expand on the neighborhoods in Fourier products multiplied by cutoffs. The fixed number of profile derivatives costs a fixed Fourier power. Absolute convergence follows from a higher finite smooth seminorm. Use the periodic transitions in this expansion. The resulting estimates are continuous on bounded sets with fixed gaps.

**The weak reading.** For jointly Borel graph tests define each $\mathcal C_J$ by (8), retaining the sign and argument of (9). This is the higher order version of [Graph (1)](../overlap_variation_graph_dec27.md). For a density with the fixed collar use the smooth marked extension of Startup §2. At fixed cutoff the transposed coefficient is a finite sum of images of finite measures by the measured products and permitted history reads. For smooth tests it is the calculated contact. Approximate in $L^1$ of the sum of the absolute image measures at this cutoff, or use uniqueness of measures tested on continuous functions on the compact array with bounded history coefficients. This gives the unique measure extension and the bounds in variation. No smooth approximation in the supremum norm of Borel tests is needed. Treat a joint hard observation as a single factor. In particular there is no product here of two distributional derivatives at an interface. This completes the proof.
