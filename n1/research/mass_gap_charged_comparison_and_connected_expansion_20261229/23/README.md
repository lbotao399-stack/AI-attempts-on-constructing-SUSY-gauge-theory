# A rooted Conn step for the finite regular intersection gas

**Scope.** At fixed output links, start with the regular components *after* the common integration and Wick sum. For their actual finite disjoint-support packing polynomial this packet proves invertibility, connected subtraction, a quadratic remainder, arbitrary-order polarization and a separated two-occurrence estimate. The last estimate takes absolute values separately over **both** marked rosters. Its constants do not involve the number of components, labels or lattice sites.

The result supplies the regular intersection-logarithm part of the second connected sum in Conn §3. The first integrated-component estimates, flagged packing and the final physical vacuum remain separate. No score change is proposed.

Import `XuGap.Sprint23CommonLog` for the full packet. All declarations are under `XuGap.Sprint23`. The external imports are Mathlib modules only. [SOURCES.tsv](SOURCES.tsv) identifies the exact source ranges at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.

## Why this is a step in the original calculation

* Integrand §3, lines 214–290, fixes the common history, joins the enlarged supports, and only then permits commuting even coefficients and the regular intersection logarithm. Components §5, lines 502–544, places this step between the elementary component sum and the restoration of exclusions. Local §2, lines 202–231, needs the estimate with one distinguished occurrence.
* Conn §1, lines 45–88, records the anchor, support, weights, branches and labels. Its (2)–(3), lines 90–149, distinguish one component carrying several labels from several marked occurrences. Local §§1–2 give the square-zero convention and the absolute coefficient norm. Odd signs must already have been collected in source order in the total even coefficient.
* Conn lines 267–274 and Local lines 382–386 put these products before final vacuum division. Each partition inverse below belongs to the *regular intersection gas*, whose unit property follows in the proof. There is no pointwise division by an overlap Pfaffian, conditional field density, exceptional packing, or physical partition function.

## Exact common polynomial and the connected term

For a finite roster $A$, nonempty supports $X_i$, and commuting even activities $a_i$, write
$$
 Z(A)=\sum_{B\subseteq A\text{ pairwise disjoint}}\prod_{i\in B}a_i,
 \quad A_D=\{i\in A:X_i\cap D=\varnothing\},
 \quad R_D=Z(A_D)Z(A)^{-1}.
$$
Here disjointness concerns the supports of different indices. Equal supports at different indices still compete. [RegularGas](../XuGap/Sprint23RegularGas.lean) proves the insertion formula by splitting the powerset and, for every site $x$,
$$
 Z(A)=Z(A_{\{x\}})+\sum_{i:x\in X_i}a_i Z(A_{X_i}).
$$
[TwoInsertions](../XuGap/Sprint23TwoInsertions.lean) computes the coefficient of a fresh label by the actual sum-norm algebra $R[\epsilon]/(\epsilon^2)$. [PackingIdentity](../XuGap/Sprint23PackingIdentity.lean) proves that this coefficient equals $Z_q=\sum_i q_i Z(A_{X_i})$. Therefore the logarithmic insertion of $p$ is $\sum_j p_j R_{Y_j}$. The normalized change at one selected support is
$$
 C_q(D)=Z_q(A_D)/Z(A)-Z(A_D)Z_q(A)/Z(A)^2
 =\sum_{i\in A}q_i K(D,X_i),
$$
$$
 K(D,E)=\mathbf{1}_{D\cap E=\varnothing} R_{D\cup E}-R_D R_E .
$$
The first summand is the joint packing. The second is the disconnected subtraction, even on contact. In particular $K(D,D)=-R_D^2$ for nonempty $D$. For increments $a+\alpha p+\beta q+\alpha\beta b$, differentiating the logarithmic insertion gives $\sum_i b_i R_{X_i}+\sum_{j,i}p_j q_i K(X_j,X_i)$. The first term transports a mixed entry already present in a single integrated component. The second is the birth controlled here. The formal identities are `log_insertion`, `mixed_covariance`, `covariance_pairs`, `contact` and `split_mixed`. As a check, `one_bridge` computes $K(\{0\},\{1\})=t/(1+t)^2$ for a single unmarked component of weight $t$ covering both sites. Independent sampling would lose this term.

[CommonLog](../XuGap/Sprint23CommonLog.lean#L13) starts directly from the two-label polynomial. In the inner β algebra let $U=Z(a+\beta q)$ and $V=[\alpha]Z(a+\beta q+\alpha(p+\beta b))$. Since $\alpha^2=0$, the α part of the logarithm is exactly $\alpha VU^{-1}$. The theorem `common_log_pairs` identifies $[\beta]\,(VU^{-1})$ with the sum just displayed. [common_log_birth](../XuGap/Sprint23CommonLog.lean#L53) subtracts transport of $b$ from this very coefficient and proves the separated bound below. In this version take $Y=X$, $l=n$, and zero $p$ away from the selected left roster. No smallness bound on $b$ is used. This algebra computes a source coefficient in a common normalized increment. Any scalar to be extracted from the resulting density must still follow the original mask prescription.

## Quantitative statements

Work in a commutative normed ring with norm-one unit and summable geometric series. The scaling estimates use a real normed algebra, and the explicit two-mark lift uses completeness. These conditions hold for finite-dimensional real or complex coefficient algebras with the stated norm properties.

Let $n_i$ be cover sizes, $o_i$ anchors and $|X_i|\le v n_i$. At fixed site and cover size $k$ assume at most $C(k+1)^4$ distinct hitting anchors. Regions lines 251–254 and 261–279 give the geometric motivation with $v=(2b+1)^4$. Set
$$
 g(a)=\sup_o\sum_{i:o_i=o}\|a_i\|e^{2n_i},\qquad
 P=\sum_{j\in B}\|p_j\|e^{l_j},\qquad |Y_j|\le v l_j .
$$
In Lean these are upper bounds for every anchor, so an empty roster is allowed. $B$ denotes any chosen left roster, in particular all entries assigned to one root. Take $0<u\le1$, $300 C g(a)\le u/16$. Choosing $u=1/(4v)$ for $v\ge1$ works in all statements and gives polynomial scale losses. For example, with $C=C_4(1+b)^4$ this makes the separated prefactor $19200 C_4 (1+b)^4(2b+1)^4$. This cost is for the regular gas only.

1. **Quadratic remainder.** For $2uv\le1$, $P,g(q)\le g$, $300Cg\le u/16$, [conn_remainder](../XuGap/Sprint23ConnMultimark.lean#L33) proves
   $$
   \sum_j\|p_j(R_{Y_j}(a+q)-R_{Y_j}(a))\|\le(2400 C/u)g^2 .
   $$
   This removes exactly the isolated distinguished occurrence. The other increment can have arbitrary external degree.
2. **Arbitrary number of marked occurrences.** For $2uv\le1$ and each direction $q_h$ satisfying $q_{h,i}q_{h,j}=0$ for all $i,j$, put $\Delta_q F(a)=F(a+q)-F(a)$. [conn_multilinear](../XuGap/Sprint23ConnMultimark.lean#L57) proves
   $$
   \frac1{m!}\sum_j\|p_j\Delta_{q_1}\cdots\Delta_{q_m} R_{Y_j}(a)\|
   \le (9600 e C/u)^m P\prod_{h=1}^m g(q_h).
   $$
   Zero budgets are allowed. No smallness condition applies to the individual directions. With $k=m+1$, choosing the differentiated position in a symmetric polarization changes $1/k!$ to $1/m!$. An unpolarized all-distinct coefficient may cost the factorial. The $m$ directions can be realized with $m$ independent square-zero tags by iterating the dual-number construction and keeping earlier entries in the constant component at each new extension. The hypothesis is within each direction only. The actual label algebra can also kill cross-products with repeated labels.
3. **Absolute separated birth.** Suppose $4uv\le1$. On $X_i$ the oscillation of a real function $r$ is at most $n_i/2$, and $r\le n_i/2$ there whenever $q_i\ne0$. On $Y_j$ assume $r\ge s-l_j/2$. For finite index type and finite-dimensional real normed coefficient algebra, [absolute_pairs](../XuGap/Sprint23AbsolutePairs.lean#L79) gives
   $$
   \sum_{j\in B}\sum_{i\in A}\|p_j q_i K(Y_j,X_i)\|
   \le (4800 C/u)e^{-s}g(q)P .
   $$
   Both source sizes are unrestricted. The choice $r=s=0$ covers contacts. For separated profiles one may take distance to the right source divided by twice a bound on physical diameter per cover unit, with $s$ the correspondingly scaled separation. If the original descendants and covers supply that bound of order $L^{-19t/20}$ at scale $t$, the gain is $\exp(-c_{\delta_0}L^{19t/20})$ as in Tests (1), LocalProducts (13) and Super lines 416–424. The physical registration of those sets is still required.

## Proof of the estimates

[RootToHit](../XuGap/Sprint23RootToHit.lean) groups a site hit by cover size **before** bounding each shell by its number of roots times the common rooted bound. The series $\sum_{n\ge0}(1+n)^4e^{-n}$ is bounded by 300 using $P_4(n)=2n^4+16n^3+72n^2+208n+300$, $P_4(n)-P_4(n+1)/2=(n+1)^4$. The finite telescoping proof applies to every truncation.

Write $H=1+2u, K_0=1+u$. The resulting site budget with weight $H^{|X_i|}$ is at most $300 Cg(a)$. Under $4uv\le1$ this still holds with the additional factor $e^{n_i/2}$. Factor the site recursion above by the smaller gas. The new factor is $1+\sum_{i:x\in X_i}a_i R_{X_i}(A_{\{x\}})$. [ConnectedExclusion](../XuGap/Sprint23ConnectedExclusion.lean) proves by strict roster induction that every such gas is a unit, $\|R_D\|\le K_0^{|D|}$, and two backgrounds of site budgets at most $u/8$ differing by at most $\epsilon u/8$ have ratio difference bounded by $\epsilon(H^{|D|}-K_0^{|D|})$. Each single-site inverse is obtained by a geometric series. The difference of the two radii pays for the position of the changed factor.

[MarkedQuotient](../XuGap/Sprint23MarkedQuotient.lean) and [MixedResponse](../XuGap/Sprint23MixedResponse.lean) prove exact affine scaling of each fresh-label difference, including in the inverse. Give each of $m>0$ directions hit allowance $u/(16m)$, undo its scaling, and pay a factor two per difference. [RootedPolarization](../XuGap/Sprint23RootedPolarization.lean) uses $m^m/m!\le e^m$. The zero-budget case follows by allowing arbitrary positive scale.

[LocalizedResponse](../XuGap/Sprint23LocalizedResponse.lean) repeats the deletion argument with a site profile $f$ satisfying $f(y)\le f(x)m_i$ on each component. [SeparatedInsertion](../XuGap/Sprint23SeparatedInsertion.lean) uses $f=e^{-r}$, $m_i=e^{n_i/2}$ and removes the radius of a fresh dual-number direction. [ConnStep](../XuGap/Sprint23ConnStep.lean) pays the left and right cover costs. [SupportAlgebra](../XuGap/Sprint23SupportAlgebra.lean) proves submultiplicativity and completeness for weighted finite monoid records. [RecordedStep](../XuGap/Sprint23RecordedStep.lean) retains unions of sites and covering balls with weight $e^{2\#\text{balls}}$. These weights must already be paid in the input norm in this instance. Finally, tagging each right occurrence with a distinct cost-one record makes its contribution a separate coordinate. This proves the double absolute sum with no volume loss.

## Shell maxima and connected estimates

A separate root can maximize each shell. For instance, take sixteen roots with unit weighted cost at shell one and a disjoint eighty-one at shell two. The hit sum at a one-unit drop is $16/e+81/e^2$. A single supremum over all roots only gives the larger term when used after the shell counts. The estimates above sum the maxima separately.

A joint budget evaluated at one root controls the supremum of a sum. The sum of the two suprema can cost twice as much, as seen by putting the maxima on disjoint roots. See the [termwise connection to the period sum](../Regular/REGULAR.md) for the distinction between a common value and a representation by localized components.

## Remaining work for the physical step

The signed-edge and weighted-word results in the pinned U03 packet control paths and Taylor tails. Its fitted-trajectory and scalar-offset source maps describe costs on a registered trajectory. The prior U13 packing result proves the graph partition and reassembly. Here the new input is a finite list of post-integration activities, and the proof controls its intersection polynomial, including its inverse and mixed increments.

The finite roster entries here must come from the *same* original common history with the slot, test, derivative, support and flag conventions intact. Still needed are the first integrated-component construction and its actual small hit costs, including a two-mark birth internal to one component, and identification of all label/record multiplications with the original even exterior coefficients. The weighted record algebra does not establish that a chosen collection of balls covers the physical support. That geometry and the cost of its enlargement must be supplied. The exceptional packing with assigned and negative tests, mask changes, restored attachments, extracted scalar, single-root transfer and passage from finite truncations to the full integrated roster remain open. In particular, the estimates give no lower bound for the physical denominator along a trajectory. The period sum, choice of limits, and full U03 regulator-to-flow theorem are outside this result.
