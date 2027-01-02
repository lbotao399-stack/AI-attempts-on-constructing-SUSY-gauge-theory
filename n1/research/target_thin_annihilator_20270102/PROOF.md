# What the exterior tests detect

We work at one cutoff with the component set, spin structure and orientation of `Paper`. The word order is always the order of the original list. Below, $[\,\cdot\,]$ is the Berezin top coefficient. Write $G(M)$ for `gaussianOn M` and put $M=C D(U)$ with the original charge and massless overlap operator. We first fix $U$ with nonzero Wilson weight. The cutoff supplies skew symmetry of $M$ there. No assertion about the rank of $D$ is needed.

## 1. Converse for a complete family of exterior tests

Let $S$ be all components above the sites at periodic lattice distance at most $t$ from $x$. Let $E_S$ be the span of the auxiliary integrals of the corrected gluino equations with differentiated index in $S$ and arbitrary ordered centered row list $P$. The contact subtraction occurs **before** the spectator $W$ is inserted. Use the pairing
\[
 b_M(A,W)=[G(M) A W].
\]
It is perfect. Given a nonzero coefficient of a Grassmann polynomial, multiplication by the ordered complementary monomial isolates it in top degree up to sign. Also $G(M)$ is a unit with inverse $G(-M)$. The scalar partition function at $U$ can vanish throughout this argument.

For a generating equation at $i$, the [contact identity](../target_thin_gluino_20270102/TargetThinGluino/Separate.lean) leaves the centered word paired with the right derivative of $W$ at $i$, up to a nonzero phase. We need to know that varying $P$ detects this derivative. Suppose the folded words for all $P$ pair to zero with some $V$. In the doubled algebra the raw copy of $V$ followed by any centered word then has zero reading. This vanishing property persists upon adjoining a raw generator on the right of $V$.

Indeed the raw generator is a linear combination of a centered letter and the auxiliary generator. The first summand just prepends a row. Move the auxiliary generator through the word, picking up its degree sign. Integration by parts with the auxiliary quadratic form expresses its integral as a linear combination of shorter centered words. The raw copy has no auxiliary coordinate and $C^2=-1$. This proves the assertion for one generator, hence for multiplication on the right by any raw polynomial. Taking the empty centered word now gives $[G(M)VY]=0$ for all $Y$, since the normalized auxiliary integral of the empty word is one. Perfection yields $V=0$. See [Traverse](TargetThinAnnihilator/Traverse.lean) and [Faithful](TargetThinAnnihilator/Faithful.lean).

Consequently $E_S^\perp$ consists exactly of polynomials with vanishing derivatives in all coordinates of $S$. In the monomial basis this just means independence of $S$. Taking the other annihilator in finite dimension gives
\[
 A\in E_S\quad\Longleftrightarrow\quad
 b_M(A,W)=0\quad\text{for every }W\text{ independent of }S .
\]
[Criterion](TargetThinAnnihilator/Criterion.lean) proves both directions. The test $W$ in the reverse implication can depend on $U$ and can be an arbitrary polynomial on the complement. Averaged measurements from a fixed list of physical fields have different quantifiers.

## 2. Projection with a computable kernel

Let $e_S$ set the coordinates of $S$ to zero. Write $F_S$ for the projection retaining just the monomials containing **all** of $S$. It is the product over $i\in S$ of the commuting projections $1-e_{\{i\}}$. For any polynomial $Y$,
\[
 [F_S(Y)W]=[Y e_S(W)] .
\]
For one coordinate the two terms which survive top-degree extraction must contain the coordinate on exactly one side. Iteration proves the formula, also for lists with repeats. The same reasoning allows a factor on the left, which is also excised. See [Fixed](TargetThinAnnihilator/Fixed.lean) and [Middle](TargetThinAnnihilator/Middle.lean).

Define $P_S^M A=G(-M) F_S(G(M)A)$. It is idempotent. Its right test under $b_M$ is exactly $e_S$. Thus the kernel on the ball is $E_S$, and $A-P_S^M A$ belongs to that space. `extract` computes the vanishing test before the final multiplication by $G(-M)$. There is no choice of a decomposition into equations. The measurability and boundedness needed to use these representatives are handled at the original finite grid.

In [OnArray](TargetThinAnnihilator/OnArray.lean) the other slots have reach at most $r$. For an original separated word at period $d$ with separation $\delta$, the single-slot equality holds when $2(d/N)(t+r)<\delta$. This is the hypothesis of the wrapped lattice comparison, including its seam convention. The limit statement uses a fixed period, the original strictly increasing cutoff selection, a bare realization with local span and $t$ shrinking in physical units. It characterizes nullity by the limit of the projected readings. It does not require a limit of the representative at each field.

## 3. Independent projections of a whole word

Let $S_a$ mark the components of occurrence $a$ in the ordered word, and let $S$ be their union. For each $a$ set to zero in $A_a$ every coordinate marked by **another occurrence**. Write the resulting polynomial as $\widetilde A_a$. In both spectators $L,R$ set all of $S$ to zero. Define
\[
 M'_{ij}=M_{ij}\,{\bf1}\{\#\{a:i\in S_a\ \text{or}\ j\in S_a\}\le1\}.
\]
In particular an edge internal to just one block counts once. Repeated occurrences of the same block count separately. Then
\[
 \left[G(M)L\left(\prod_a P_{S_a}^M A_a\right)R\right]
 =
 \left[G(M')e_S(L)\left(\prod_a\widetilde A_a\right)e_S(R)\right].
\]
For the induction let $s$ be the first block, $T$ the union of the rest and $J_s M$ the matrix obtained by setting to zero the rows and columns indexed by $s$. Excising $s$ sends $G(M)$ to $G(J_s M)$. Move the first projection to the outside factors by the top-degree identity. In the tail the quadratic form becomes $J_s M$. The remaining Gaussian $G(M-J_s M)$ commutes with the other factors and the tail projections excise $T$ from it. Thus the new quadratic form is
\[
 J_T(M-J_s M)+\operatorname{mask}_{\rm tail}(J_s M).
\]
Inspecting a single entry gives the displayed occurrence count. No odd factor is commuted past another. The [product identity](TargetThinAnnihilator/AllPieces.lean) and [entry calculation](TargetThinAnnihilator/Incidence.lean) are separate lemmas.

If every factor is already independent of the other marked blocks and the spectators are independent of all of them, the polynomial on the right is the original ordered product $Y=L(\prod_a A_a)R$. We impose this condition on the **original** factors only. For disjoint marked balls, the change $D'=M'-M$ is supported on edges crossing between two marked balls. Diagonal block entries, edges to the unmarked region and the entire unmarked submatrix stay unchanged.

## 4. Integration with the original vacuum

Take separation $d(x_a,x_b)\ge t_a+t_b+r$ with integer $r>0$. Write $m$ for the marked population or an upper bound on it. With radii at most $d_0$ and $k_0$ factors, one may take $m=12k_0(2d_0+1)^4$ even on small tori. On the live support the [bare kernel bound](TargetThinAnnihilator/BareKernel.lean) and the single charge partner give
\[
 |D'_{ij}|\le b=\min(1,300(511/512)^{\lfloor r/2\rfloor})
 \le301 e^{-\gamma r},\qquad
 \gamma=-\tfrac12\log(511/512).
\]
This uses the Dirac kernel itself. It requires no decay estimate for its inverse.

Factor $G(M')=G(M)G(D')$ and expand the second factor. Its order $j$ term has $2j$ raw letters, a factor $1/(2^j j!)$ and a product of $j$ matrix entries. Repeated letters vanish. The number of surviving ordered lists is at most $m^{\underline{2j}}$, with no contribution when $2j>m$. Keep the words to the left of $Y$. Let $V(F)$ be the integral over gauge fields of the modulus of the full unnormalized density of $F$, including the Wilson weight. If $V(\lambda_I Y)\le B_j |Z_0|$ for every such list $I$ of distinct letters, [JointPrice](TargetThinAnnihilator/JointPrice.lean) bounds the difference of the two normalized readings by
\[
 \sum_{1\le j\le\lfloor m/2\rfloor}
 m^{\underline{2j}}\,\frac{(b/2)^j}{j!}\, B_j .
\]
Here $Z_0$ is the original lattice vacuum. The changed Gaussian occurs only in the numerator. The proof takes the entry bounds and absolute values under the single integral before using the common vacuum. A signed expectation estimate on $\lambda_I Y$ alone does not justify this step.

For $B_j=A H^j$, $A,H\ge0$ and $m^2 b H\le2$, the sum is at most $A m^2 b H$, by the exponential series on $[0,1]$. This yields [Suppression](TargetThinAnnihilator/Suppression.lean).

## 5. Which centered estimates suffice

The [occupied-word formula (3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) relates the doubled calculation to the microscopic matrix element, with a unit phase depending on the number of letters. Use the normalized auxiliary integral in the preceding gluino calculation. Let $V_X(P)$ denote the variation of the folded word of centered letters in the order $P$. The following transfer in Lean is algebraic and does not use a bound for the inverse Dirac operator.

Start from a raw prefix and a centered suffix. In the doubled reading replace the last raw letter $i$ of the prefix with the centered letter at the head of the suffix $w$. The exact correction is the negative of the reading with the auxiliary derivative of $w$ at the charge partner $i^*$, times
\[
 (-1)^{|w|} C_{i,i^*}.
\]
This is [Peeling](TargetThinAnnihilator/Peeling.lean). The factor has modulus one. For a raw word without repeats the differentiated suffix has at most one surviving deletion, up to a unit phase. Each such branch spends a disjoint charge pair. Keeping track of the available pairs bounds the resulting sum by $2^{\lfloor |P|/2\rfloor}$ times a common centered price. Repeated raw coordinates give zero directly. The more precise [raw_price](TargetThinAnnihilator/LetterPrice.lean) uses only sublists of the original parity retaining every letter whose partner was absent.

For distinct components, attach a price $Y_0/d_i^p$ to each letter, where $Y_0\ge1$, $p\ge0$ and $d_i$ is the minimum of the cap $K\ge1$ and one plus the distance to any other letter. Dropping letters can only increase the distances of the survivors. Every discarded coordinate originally had a partner at the same site, hence its original distance was one. The product price of a surviving sublist is therefore bounded by the original product. This proves the assertion on distances in [PreserveDecay](TargetThinAnnihilator/PreserveDecay.lean).

Now let the undeformed $Y$ admit a finite expansion into raw words of length at most $q$, with pointwise coefficient bounds $b_i\ge0$ on the live set. Assume the measurability and boundedness recorded by `Tame` for the original observables. No measurable selection of the expansion coefficients is needed, since the pointwise estimate is integrated using the finite list of majorants. Assume
\[
 V_X(P)\le B |Z_0|\qquad (|P|\le q+m).
\]
Applying the transfer after prepending the $2j$ raw letters gives $B_j=A\,2^j$ with $A=(\sum_i b_i)2^{\lfloor q/2\rfloor} B$. Thus with $m^2 b\le1$ we obtain
\[
 \big|\omega(\text{independently reduced word})-\omega(Y)\big|
 \le602\, A m^2 e^{-\gamma r}.
\]
[Separated](TargetThinAnnihilator/Separated.lean) gives a uniform threshold for any $\epsilon>0$ when $r\ge\delta z$ with $\delta>0$ and $(1+A)m^2\le D z^a$. The threshold precedes the choice of the lattice, the word and the expansion.

### Relation to the analytical argument

At fixed period and retained level, [joint schedule variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md) with zero event probes has precisely the distance product with $Y_0=y^{10^{-9}}$ and $p=3/2-10^{-9}$ in that paper's notation. It integrates the norm over the full history. Taking the empty output, [physical current deletions (3)](../overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md) records the common-vacuum bound including order zero. These references explain the centered input and its normalization. The Lean proof takes the displayed centered estimates as hypotheses. Applying the references to actual data still requires their analytical hypotheses and identification of the microscopic reading on the selected history.

For fixed word length and bounded lattice radii only a fixed upper order is requested, by [Population](TargetThinAnnihilator/Population.lean). For growing radii there is no uniformity in the number of probes in the cited estimate. The numerical condition in `separated` must then be supplied for the growing range of orders, or replaced by a separate summable bound in the order-by-order formula of Section 4.
