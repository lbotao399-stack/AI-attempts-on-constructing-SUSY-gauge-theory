# Adaptive extraction of two trees in a signed Wick determinant

## Result and scope

For the primitive two-leg coefficient of order $V$ defined below, the construction gives an exact sum of **signed residual minors**. Each summand exposes precisely $2(V-1)$ contractions. The remaining primitive test uses at most $V-1$ cuts. Its choice depends only on the exposed partial matching. The procedure needs neither an extendable first tree as input nor a fixed list of cuts for every Wick permutation.

Write $\|K\|_{\rm Schur}$ for the larger of the maximum absolute row sum and maximum absolute column sum. Put $n=V-1$. With the slot reserve below, the Schur bound, including the exponential divisor, is

$$
 \|K_V^{\rm prim}\|_{\rm Schur}
 \le \eta^V\,\frac{2^n(2n)!}{V!}
 \le \eta^V 8^n\,\frac{V!}{V^2}.
 \tag{1}
$$

This is a uniform **Gevrey-one upper bound**. With bounded multiplicity of each signed site in the list and uniform weak $\ell^{4/3}$ rows and columns, [DISTINCT.md](DISTINCT.md) strengthens it to **$(C\eta)^V\sqrt{V!}$**. That note proves a charged transfer under explicit localization hypotheses and gives a first-moment variant and one marked variation.

[BARRIER.md](BARRIER.md) proves matching lower bounds up to exponential factors for methods taking absolute values separately after exposing two full trees. The row-and-column square-sum class admits factorial growth even with distinct site slots. The stronger class admits square-root factorial growth already for a local quartic test against the original flat band. No lower bound on the signed physical response follows.

The fixed-volume source is the regular higher log in Reset (1) at a wholly good exterior. Integrand §1 and Rectangular §3 give the ordered particle/hole and pairing conventions. Components §1 specifies the anchor weight and even degrees. Components §5 treats the integrated step. Sparse (5) gives a volume-dependent exponential estimate. For the terminal calculation take the common normal symbol with actual projected labels, including all spin, colour, seam and amputation signs. The contraction $C$ can be the interpolated dressed transition of the matched pair **provided** the bounds below hold. No positivity, translation invariance, inverse covariance or estimate on the normalized interacting denominator enters (1). The source pins and proposal provenance are in [SOURCES.tsv](SOURCES.tsv).

## The coefficient

Use $V$ labelled occurrences of even degree $d_i\ge4$, with their original coefficients and ordered, locally numbered slots. Open one row and one column, rooted at occurrences $a,b$ which may agree. Order the remaining $m$ rows and $m$ columns by a fixed convention, carrying the exterior sign. A mismatch gives zero. A full permutation gives a multigraph $G$ on the occurrences. Every pair has its own edge identity. Insert one auxiliary edge $ab$ to form $G^+$. Every augmented degree is even. A completion passes exactly when every nontrivial augmented cut has at least four edges. Equivalently, on every nonempty proper side $A$,

$$
 |\delta_G A|+1_{a\in A}+1_{b\in A}\ge4.
 \tag{2}
$$

For a cut containing both marks on one side use the opposite side. The auxiliary edge may be a loop. This is the specific proper-two-leg-free restriction of the 1435 and 1440 proposals. $K_V^{\rm prim}$ sums the passing Leibniz terms with original coefficients, all ordered choices of open slots and $1/V!$. It is a formal occurrence expansion before dividing by any partition function. A graph filter can break cancellations of repeated exterior letters. If the source convention first discards zero words, apply the formula only to the remaining lists. The upper bound can drop such list restrictions after taking the norm. Identifying this restricted coefficient with a resummed physical self-energy requires a separate signed insertion argument.

### Scope of the cut projection

The order variable $V$ counts occurrences. In Sparse (5) the volume is the number of lattice sites, which will be denoted by $|\Lambda|$ here. The estimate in Sparse is $\exp(|\Lambda|w/1000)-1$. Components §5 sums an integrated scale step. Neither estimate identifies our terminal primitive projection with the normalized covariance derivative.

A two-site calculation shows why even distinct slots do not suffice for this identification. Use the convention $\omega_C(b_i c_j)=C_{ji}$, let $J_i=b_{ri}c_{ri}b_{si}c_{si}$ for $i=A,B$, and take two independent species with covariance blocks
$$
 C_r=\operatorname{diag}(x_A,x_B),\qquad
 C_s=\begin{pmatrix}y_A&u\\v&y_B\end{pmatrix}.
$$
All signed letters in $J_AJ_B$ are distinct. For $Z=\omega_C(\exp(t_AJ_A+t_BJ_B))$ the two linear coefficients are $x_i y_i$ and the mixed coefficient is $x_A x_B(y_A y_B-uv)$. The two occurrence orders cancel the divisor $2!$. Thus
$$
 [t_A t_B]\,\partial_{x_A}\log Z=-x_Buv.
$$
The same entry of $T=\Gamma(I-C\Gamma)^{-1}$ with $d\log Z=\operatorname{Tr}(dC\,\Gamma)$ has this mixed coefficient. Indeed the linear response at each site is supported on that site's two coordinates, so the mixed term of $\Gamma C\Gamma$ has zero $rA,rA$ entry. In contrast both open $rA$ slots lie at $A$ in the primitive projection. At most two edges can cross to $B$, and the auxiliary edge is a loop. The primitive coefficient in this entry vanishes. The missing contribution contains two crossing $s$ lines and an internal $rB$ contraction. This example concerns the algebra of the projection. It makes no assertion about the coefficients of the running gauge theory.

## 1. Extraction without a preassigned first tree

Call a partial matching $F$ sparse when every nonempty vertex set $A$ contains at most $2|A|-2$ of its edges. A tight set attains equality. Two tight sets meeting at a vertex have tight union by supermodularity of the internal edge count and modularity of vertex cardinality. Singletons are tight. Thus maximal tight sets partition the vertices. Adding an unused edge preserves sparsity exactly when it joins different blocks.

If $F\subseteq G$ is sparse, $|F|<2n$ and $G$ passes, an eligible edge always exists. Otherwise all crossing edges of the tight partition already lie in $F$. Each block $A$ is proper and contributes at least $4|A|$ incidences in $F$ including the external marks, by tightness and (2). Summation gives $2|F|+2\ge4V$, impossible. Starting at the empty set, select uniformly from the eligible edges of $G$ until $2n$ have been exposed. This calculation on a monomial only establishes the weights. Section 3 regroups them before any absolute estimate.

## 2. Why a full sparse set splits into two trees

Here is an elementary packing proof, also checked in Lean. At first every edge of the full sparse set $B$ may be red or blue. For allowed sets $R,S$ and vertex partitions $P,Q$, write $A(P,Q)$ for the union of red-allowed edges crossing $P$ and blue-allowed edges crossing $Q$. Maintain

$$
 |A(P,Q)|+2\ge |P|+|Q|.
$$

Initially the union consists of edges crossing the common refinement. Summing sparsity inside its blocks proves the inequality since $|B|=2V-2$.

For an edge with both options, suppose deleting either option fails. The two witnesses $(P,Q),(P',Q')$ are tight. The edge crosses only $P$ in the first pair and only $Q'$ in the second. For the componentwise common refinement the available set is their union. For the componentwise common coarsening it lies in their intersection **minus that edge**. The total number of blocks of the two new pairs is at least the old total. Indeed, rational functions constant on blocks have dimension the block count. The intersection of the two spaces equals the space for the coarsening, and their sum lies in the space for the refinement. Apply the dimension identity in both colours. The two new feasibility inequalities now contradict tightness by at least one. Hence one option can always be deleted.

At the end each colour connects all vertices by testing against the one-block partition in the other colour. Each has at least $V-1$ edges and together they have $2V-2$, so both are trees. Use any fixed choice from $B$ alone.

## 3. Exact interpolation and signs

Fix an ordered sparse extraction $e_1,\ldots,e_k$, $k=2n$, with final set $B$. Let $F_i$ be its first $i$ edges, $0\le i<k$. Every unused member of $B$ is eligible at step $i$. In any completion with residual permutation $\sigma$, let $s_i(\sigma)$ count the residual edges joining different tight blocks of $F_i$. The probability of this order in a passing completion is exactly

$$
 \prod_{i=0}^{k-1}\frac1{k-i+s_i(\sigma)}
 =\int_{[0,1]^k}\prod_{i=0}^{k-1} t_i^{k-i-1}\,
    \prod_{f\in\sigma}\prod_{i:\,f\text{ crosses }F_i\text{ blocks}}t_i\,dt.
 \tag{3}
$$

The power is nonnegative even at the last step. Eligibility here uses the endpoints of the residual pair, with the **same** block partition for every completion of the extraction. Thus use the residual matrix $M(t)$ obtained by multiplying each remaining entry of $C$ by the corresponding product in (3). Previously extracted edges appear as bare factors. The common sign $\epsilon_B$ is the sign of the full permutation that uses $B$ and the increasing bijection on the remaining rows and columns, multiplied by the external ordering sign. Every other completion has this sign times its residual permutation sign.

The two trees cross each nontrivial cut at least once each. In the augmented graph every cut is even. A bad cut therefore crosses each tree once, misses the auxiliary edge, and has **zero** residual crossings. Define $\mathcal C_B$ by listing the nonempty sides away from the root that cross each tree once and miss $ab$. The unique red edge crossing such a cut determines its two sides by deletion in the red tree. Consequently $|\mathcal C_B|\le n$. This list is found before expanding the residual determinant. For $D\subseteq\mathcal C_B$ put $M_D(t)_{ij}=0$ whenever the endpoints are separated by any cut of $D$, leaving other entries unchanged. For each ordered extraction use

$$
 \epsilon_B\prod_{e\in B} C_e\;
 \int_{[0,1]^k}\prod_i t_i^{k-i-1}
    \sum_{D\subseteq\mathcal C_B}(-1)^{|D|}\det M_D(t)\,dt.
 \tag{4}
$$

To check the identity, expand the minors just for this verification. A residual monomial gains the product over critical cuts of one minus its zero-crossing indicator. Every failing completion disappears. Every passing completion gains (3). All its extraction probabilities sum to one by Section 1. Sum (4) over ordered sparse partial matchings. This proves the signed identity including parallel pairs. For $V=1$ the empty extraction and empty cut family give the original determinant. For $m<k$ there are no passing completions.

### Sign of the completion and fixed cuts

Use the column-to-row convention for permutations. Let $\pi_0$ extend the forced pairs by the increasing bijection between unused columns and unused rows. Let $\widehat\sigma$ act on the unused columns by $\sigma$ in increasing coordinates and fix the used columns. Every extension is uniquely $\pi_0\circ\widehat\sigma$. Hence its sign is $\operatorname{sgn}\pi_0\operatorname{sgn}\sigma$. The original reordering and open-slot sign multiplies this expression once. In the projected particle–hole convention the reverse pair uses $H(I-Q)(I-H)=-HQ(I-H)$, exactly compensating the transposition to canonical order. For general unprojected ordered letters the two contractions in Rectangular (7) must be retained.

With $a$ outside each listed side, the critical family can equivalently be written
$$
 \mathcal C_B=\{\varnothing\ne S\subseteq [V]\setminus\{a,b\}: |\delta_B S|=2\}.
$$
Each of the two trees must cross such a cut once. This description is independent even of the choice of the two-colouring of $B$. It is fixed throughout the residual determinant. The auxiliary edge has no covariance factor.

## 4. Schur estimate and degree reserve

Assume every row and column has Euclidean norm at most $L\ge1$. Each block multiplier, one inside blocks and $t$ between blocks, is Gram with vectors $\sqrt t\,e_*+\sqrt{1-t}\,e_{\rm block}$. Each cut mask uses $t=0$. Tensor these unit vectors with coordinate vectors on the row side and the columns of $C$ on the column side. The residual determinant is bounded by $L^{m-k}$ by exterior Cauchy-Schwarz and Hadamard, including repeated site indices. For fixed unordered $B$, the integral of the density alone is $1/k!$. Summing all orders costs at most one. The cut sum costs at most $2^n$.

For slot coordinates $s_j(\alpha)$ including the internal labels, require

$$
 \sup_z\sum_{\alpha}\sum_{j:s_j(\alpha)=z}|c_\alpha|H^{d_\alpha}\le\eta,
 \qquad H\ge8\sqrt L .
 \tag{5}
$$

Use the weighted label mass once per vertex. For a fixed pattern, Cauchy-Schwarz with this common measure separates the products on the two trees. In either squared tree prune leaves away from the marked row. Given the parent assignment, the sum over a child with a prescribed slot site is at most $\eta$. Summing that site against the squared edge costs $\eta L^2$ by the appropriate row or column. The root costs $\eta$. The opposite external site is already summed through its label. The result is $\eta^V L^k$ in either Schur direction. No unweighted site sum of a single propagator occurs.

Temporarily sort the slots of each occurrence into row and column order, carrying the original sign. For a degree vector of sum $D=2m+2$, freeze the row count at every occurrence. There are at most $\prod_i(d_i+1)$ choices. A fixed row count specifies exactly which local positions are of each type in this ordering. In the leaf estimate any prescribed sorted slot costs at most (5), since that sum covers **all** original slots. There are at most $D^2$ ordered mark choices and $\binom{m}{k}^2 k!$ unordered partial matchings. Discarding restrictions after the Gram estimate is harmless. The bound per choice of degrees and row counts has the factor

$$
 D^2\binom{m}{k}^2 L^m H^{-D}
 \le 2^D 2^{2m} L^m H^{-D}\le 2^{-D}
$$

since $D\ge4$. The remaining sum is at most
$[\sum_{d\ge4}(d+1)2^{-d}]^V=(3/4)^V$.
Together with $2^n k! / V!$ this proves the first bound in (1). The second uses $\binom{2n}{n}\le4^n$. The calculation is independent of both the volume and the allowed degrees.

The explicit constant in (5) is sufficient. An arbitrary fixed $H>\sqrt L$ also gives a Gevrey-one bound with a larger exponential base. Choose $s>0$ with $(1+s)\sqrt L<H$. Use $\binom m k\le(1+s)^m s^{-k}$, then absorb $D^2$ into a slightly larger geometric ratio below one. The remaining product of degree sums is finite and $s^{-2k}$ is exponential in $V$.

## 5. Physical boundary and replay

For a fixed coarse cover scale, converting the physical anchor norm into (5) requires enough spare letter weight after projection and enough cover decay to sum anchors incident on a slot. For example, a spare factor $e^{-\delta n_b(X)}$ and $d(o,z)\le C b n_b(X)$ give a summable bound over anchors at fixed $b$. A spare degree ratio absorbs the slot multiplicity. These uniform reserves and the interpolated row and column bounds are explicit physical inputs. No such uniform statement over varying $b$, rough exteriors or a resummed covariance is asserted here. The mixed counterterm derivative bound of the 1455 proposal, reassembly of proper insertions with the actual signs and symmetry factors, endpoint nonvanishing and the U05 physical limit remain open. The estimate does not give a positive analytic radius.

[Formal scope](CHECKS.md) and the [replay record](../REPLAY.md) separate the checked graph and norm lemmas from the assembly of the physical coefficients. [BARRIER.md](BARRIER.md) identifies the exact loss in a fully exposed two-tree estimate.
