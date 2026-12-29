# U15. Shared lifts, fundamental words and the cost of a missed read

**Finite result.** Fix the links and all frame-independent instructions on a finite connected graph of potential reads, merging aliases first. Before any adaptive restriction or weighting, the full arrays obtained by independent probability Haar framing at the vertices have equal laws exactly when one conjugator works for all based fundamental words. Otherwise their compact orbits are disjoint. Equality passes to every common measurable program on that array. Its converse can fail for a particular program.

For the magnetic seam, one must distinguish the original cover convention from a link with an endpoint transition inserted. On a plaquette crossing both seams the latter convention, used without its central correction, flips the fundamental trace. The two framed input laws then separate for **every nonzero cover trace**, including the strict small-plaquette region. With the actual cover conversion the laws agree exactly. The original prescription works on the cover. The counterexample concerns a change of convention in an implementation.

**Scope.** This is a local test and a quantitative comparison under specified primitive estimates. It does not certify a selected interacting history, the Pair margin, the ordered limits or a score change. See [SOURCES.tsv](SOURCES.tsv) for the evidence IDs used below. The comparison examines Candidate 87–100 and 116–179 against Peer 7–35 and 43–49 and Tags 5–45. Public files are frozen at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The entry points for earlier results are Score 86,108, Map 18–22, Review 20–24 and Receiver 17–61. The existing pair/vacuum base in Receiver belongs to **one P regulator**. It does not identify the P and A raw measures.

## 1. Build the comparison before collapsing a list

Use Pair 12–43 and 104–197. In the two-period comparison keep the same bare cutoff, wave, shifts, scalar **per site**, numerical field matrices and A trial. The smaller ordinary A torus is an intermediate geometry. In P, $n_s=nL^s$, $V_s=n_s^4$, $b_s=\lceil(\log x_s)^2\rceil$, $T_s=n_s/b_s$. The original smaller side is fixed after choosing $x$. The large A side is a power-of-three multiple. Keep the unsubtracted zero and kinetic readings in their actual rows with the good indicators. The per-site residual refers to the scalar **produced by the step** relative to the common subtraction. The prescribed compensators themselves have equal per-site values by definition.

For one coefficient, build the following finite record on each relevant lattice before summing placements, taking marginals or erasing scalar supports.

* Retain every traversed site, parent projection, contraction and direct subtraction, the complete paths of grouped differences, spin signs, root choices, external slots and versions of all raw, reference and clipped arguments. A nonlocal kernel represented only by its endpoints must first be split into translates. Keep ordered multiplicities.
* For each accessed cell include the full closure test, packing and subdivision queries, priority and tie data, transported net order, and all processed faces on which the decision depends. Descend in dimension to close the predecessor list. The finite color-order packing has its own bounded determination window. A bound for the widths of four nested faces alone need not cover the packing queries.
* Keep every used negative result, including no-flag and unchanged branches, plus its full stencil. Carry the original restored exclusions, assignment and priority queries, send/accept data, protectors, incident seed identities and incompatibility links. An optional test already omitted in the bounded extension is not reimposed. If a minimum-priority component is actually inspected, include that inspection or use the exact single-field marginal within its stated scope.
* Include all eligible predictor labels and their exact probabilities, even when several labels give the same matrix. Keep the two tree choices distinct. Include all retained Gaussian coordinates and crossing rows after truncation **before** composition, means and the entire covariance submatrix, together with the ordered determinant and ratio lists.
* Index physical frames at a site once. A stored forward link key also includes lattice level, field version, assigned pass, instruction identity and actual hybrid membership. A backwards read uses the inverse of the same stored value. Different versions may use the same tag without having equal outputs. Retain every occurrence of each key.

These are the operations in November pp. 37–38 and 945–947, Repair 14–75 and 107–150, Integrand 119–183 and 204–261, Gaussian 127–131 and 215–235, Lifts 26–52 and 161–181, Fixed 168–209 and 236–287 and Typed 7–23. Earlier work already proves the conditional finite marked comparison and the one-mark/joined arithmetic (Ledger 15–25,45–48). The checks below address the input to those deductions.

### Integer lift and the coloring law

Take the complete incidence graph, identifying aliases that really are a single physical site. Work one coordinate at a time. For each oriented edge record the signed step $d_e$ and verify $d_e\equiv a_y-a_x\pmod n$ with the actual representatives. Choose routes $t_x$ from $r$ with $t_r$ empty. Write $D(w)$ for signed displacement and $L(w)$ for the sum of absolute coordinate steps. For every edge test

$$
 L(t_x e t_y^{-1})<n .
$$

The displacement of this closed word is divisible by $n$ and bounded in absolute value by the displayed cost. It vanishes. Thus $X_x=a_r+D(t_x)$ projects to the given representative and $X_y-X_x=d_e$ on every edge. Addition and reversal now give the identity on every walk. No simple connectivity of the read region is required. This works from either torus. A lift built on one side specifies the counterpart by reduction on the other side, up to a common anchor translation. A separately supplied counterpart must actually match this projection and the list data.

A sufficient test is $2R+B<n$ with every route cost at most $R$ and every tested step bounded by $B$. For a connected cover of $m$ radius-$b$ balls, choose a tree of overlapping or nearest-neighbor balls, routes of at most $m-1$ center steps of size at most $2b+1$, and include final offsets and all extra query windows in $R$. For example $R=(m-1)(2b+1)+b+R_{\rm extra}$ works when the added offsets have the asserted bound. Include every actually tested adjacency in $B$. Auxiliary sites use their own scaled period and offsets. A sum of layer cover counts alone does not certify these routes.

In particular $|Y-X|+|v|<n$ implies $Y\equiv X+v\pmod n$ exactly when $Y=X+v$. Use $v=0$ for aliases and all eligible $v$ for directed adjacencies on both sides. A complete observed translation cycle would add $mv$ in a nonzero coordinate and return to its starting value for some $m>0$, an impossibility. See [SharedLift](../XuGap/Sprint18SharedLift.lean), especially `lift_all`, `common_adjacency` and `missing_site`. Geometry 15–67 previously treated bounds for coordinate chains and injection of a given lift.

For $h=384$, $r_*=1000H$, the physical color window has radius $hr_*$ and the auxiliary mark window at $hx$ has radius $h^2r_*$ on side $hn$. Apply the tests to their entire unions, including the displacement margin. In each eligible displacement cycle sum one missing letter by November (118.3), then sum the other gaps by its open identity. Apply the same rule at the ends of the remaining open intervals, allowing empty words. The resulting joint distribution is the product of normalized open insertion weights on the maximal observed runs. All constants depending only on lengths divide out. Common directed adjacencies therefore suffice, even if separate runs share a cycle on just one side. Apply the original independent factors across displacements and auxiliary sites, sharing all aliases. This uses Spin 20–72 and Color, with the normalized deletion steps in ColorLean 18–65.

**Sharp failure of injection alone.** Observe $0,1,2$ in sides 3 and 9 along one unit direction. Both maps are injective, but $|0-2|+1=3$. In side 3 the endpoints must differ. In side 9 they agree with probability $1/4$. Indeed the open words $aba$, $a\ne b$, have weight 4 each and the all-distinct words have weight 6 each, giving $12\cdot4/(12\cdot4+24\cdot6)=1/4$. The uniform-proper value $1/3$ is irrelevant. This is a displacement-factor test. For arbitrarily large valid periods take all $n\ge3$ consecutive sites on a unit cycle versus the same segment on side $3n$. In the larger cycle the endpoints are independent uniform colors by (118.3) and the two gaps between the endpoints. The small cycle still forces inequality. This detects the latent record, without assuming a particular output sees its entire color data.

## 2. Non-tree tests for a single history

Let $A,P$ denote two aligned arrays of group elements (here the letters label the two inputs to a comparison). Write $A(w)$ for the ordered word and $H_A(e)=A(t_x)A_eA(t_y)^{-1}$ for its based test. Tree edges give identity in either orientation. Parallel edges and loops must still be checked. For any prescribed $k$ the following are equivalent.

1. Every edge satisfies $H_P(e)=kH_A(e)k^{-1}$.
2. There is a site map $h$ with $h_r=k$ and $P_e=h_x A_e h_y^{-1}$ for every stored key.
3. Every closed word based at $r$ is conjugated by this same $k$.

Indeed the only possible choice is $h_x=P(t_x)^{-1}kA(t_x)$. Substitution gives the edge equations, which telescope on walks, including inverses. Taking the based tests recovers the first condition. This proves completeness with arbitrary routes. A rooted tree just saves work. Use separate roots on disconnected components **after** joining shared physical keys. See [FundamentalWalk](../XuGap/Sprint18FundamentalWalk.lean), `align_unique`, `based_iff` and `closed_iff`.

For the full framed array $g\cdot U$ with one independent Haar $g_x$ per vertex, gauge equivalence suffices by the single translation $g'_x=g_x h_x^{-1}$. Conversely the entire orbit of $A$ is a compact image of the site group, hence closed and measurable on a finite roster. Intersection with the orbit of $P$ at $g\cdot P=g'\cdot A$ would give $P=(g^{-1}g')\cdot A$. Without such an $h$, the orbit of $A$ has respective masses one and zero. See [OrbitLaw](../XuGap/Sprint18OrbitLaw.lean), `separated_laws` and `law_iff`, and [NativePair](../XuGap/Sprint18NativePair.lean), `Native.actual_law_iff`. This argument applies at fixed links before repair weighting. Neither arbitrary posterior frame laws nor injectivity of an individual program output is required.

**Why separate trace comparisons fail.** On two loops take $A=(a,a)$ and $P=(a,bab^{-1})$ with $ab\ne ba$. Each individual loop is conjugate. The mixed word (second loop times inverse first) is identity only for $A$. In the native example $a=\Omega_1$, $b=\Omega_2$, it is $-I$ for $P$. All single-generator fundamental traces agree.

### The actual magnetic corner

Follow Matrices 7–44,72, Cocycle 35–49 and Seam 5–11. In the initial-end convention let $\Gamma(k)=\Omega_2^{k_2}\Omega_1^{k_1}$, $c=-I$, and $s_x$ be the sheet of the lift. A positive link with representative value $U_e$ has cover value $L_e$ and endpoint-inserted value $B_e$ given by

$$
 L_e=\Gamma(s_x) U_e \Gamma(s_x)^{-1},\qquad
 B_e=U_e\Gamma(s_y-s_x).
$$

Since $\Gamma(k)\Gamma(l)=c^{k_1l_2}\Gamma(k+l)$,

$$
 \Gamma(s_x)B_e\Gamma(s_y)^{-1}=c^{q_e}L_e,\qquad
 q_e=s_{x,1}(s_{y,2}-s_{x,2}).
$$

Store each positive bond once and invert that stored value on reversal. Use $\Gamma(s)=\Omega_2^{s_2}\Omega_1^{s_1}$ and the right endpoint insertion on a positive seam crossing. Matrices 12–44,72, Cocycle 35–49 and Seam 5–11 give, with $c=-I$,
$$
 \Gamma(s_x) B_e \Gamma(s_y)^{-1}=c^{q_e}L_e,\qquad
 q_e=s_{x,1}(s_{y,2}-s_{x,2}).
$$
Centrality transports this formula through products and inversion. Translating the sheets by $b$ adds $b_1(s_{y,2}-s_{x,2})$ to the walk exponent. It preserves every closed exponent and conjugates the cover holonomies by the same $\Gamma(b)$. A matrix-valued closed read need not be unchanged. For $L=h\cdot B$ with prescribed $h_r=\Gamma(s_r)$, all based exponents must be even and this suffices. With a free root require a single simultaneous conjugator.

At the double crossing the route $12$ has exponent $s_{x,1}+1$ and $21$ has exponent $s_{x,1}$. Thus the uncorrected square is conjugate to $-A$ for cover holonomy $A$. In the fundamental operator norm the exact one-square discrepancy with a free root is
$$
 \min_{k\in SU(2)}\|-A-kAk^{-1}\|_{\rm op}=|\operatorname{Tr} A|.
$$
Indeed the trace gives the lower bound by $|\operatorname{Tr}X|\le2\|X\|_{\rm op}$. An eigenline interchange with determinant one conjugates $A$ to $A^{-1}$, and $A+A^{-1}=(\operatorname{Tr} A)I$. This proves attainment, including scalar $A$. A zero trace removes only this single obstruction. Convert locally by $B_e^{\rm corr}=c^{-q_e}B_e$ **before** the fundamental tests. Then $L=\Gamma(s)\cdot B^{\rm corr}$ on the whole shared lift. This leaves the global magnetic period unchanged.

## 3. Repeated tags and what a program actually sees

Suppose the complete common lift has matching raw link data up to one site map $h$ on every shared key, with the coarse map induced at the fine roots. Use the preceding corrected conversion when changing coordinates. Couple the exogenous instruction windows by their joint marginal and set $g'_x=g_xh_x^{-1}$ once per site. Then $g'\cdot P=g\cdot A$ on all queried links. The original closure test agrees. On a failure, induction over dimensions gives identical processed boundaries, hence the same ordered first passing net member, including threshold ties. On a pass the original assigned bonds agree. Undoing the frames therefore yields endpoint covariance. Any unmatched link, altered held argument or missing predecessor still needs a separate comparison. Existence of an extending fit uses Repair 66–127. The comparison also transports the fixed spin frame along each lifted path. A fine nearest-neighbor step projects to zero or one parent step and the lift of the projection respects periods. Use the induced parent root gauge on the entire child block.

For a predictor rooted at $Ly$ the candidate transforms by $a'_x=h_{Ly}a_x h_x^{-1}$. The objective and eligibility loops conjugate at the root, so ties, labels, counts and the exact sampling probabilities agree. Connector samples and the selected predictor have the same endpoint transformation. In tree gauge $vu^{-1}$ conjugates at the left endpoint of the link, so the radial clipping commutes, including its zero continuation outside the chart. Hybrid membership uses the same actual priority and negative tests. A grouped transport difference receives the same endpoint actions on both paths. Radial Hilbert–Schmidt truncation commutes with those unitary actions. On common retained Gaussian windows use the full marginal with $C[I,I]$, with the original scale factor. Altered stationary rows or altered coefficients on common sites are separate differences. This reasoning requires equality on the held data. It does not differentiate an indicator. See Predictor 24–86, Repair 174–194 and 242–259, Fixed 263–287 and November p. 37.

**A second exact test for incidence signs.** For a finite group, write $i$ for an occurrence, $r(i)$ for the row and $v(i)$ for the physical site. With uniform independent site variables $\sigma$ consider the tied arguments $\eta_i=\sigma_{v(i)}$ and $\eta'_i=\varepsilon_i\sigma_{v(i)}$. The sums over assignments agree for every function invariant under a common left multiplication in each row if and only if

$$
 \varepsilon_i=a_{r(i)}b_{v(i)}.
$$

Sufficiency uses the row invariance and one permutation of each site variable. Necessity follows by testing membership in the set of factorizable arrays. Every untwisted array belongs to it. Membership of a twisted array is independent of $\sigma$ and equivalent to the displayed condition. On the bipartite incidence multigraph this is the gauge equation from the unit field with values $a_r,b_v^{-1}$ at the vertices. Thus it suffices to check fundamental words, including two-edge parallel cycles. [RepeatedRead](../XuGap/Sprint18RepeatedRead.lean) proves this with natural-valued detectors and an arbitrary additive codomain in the sufficient direction. Without row invariance a single site shift suffices when $\varepsilon_i=b_{v(i)}$ for every occurrence. Conversely a differing pair of twists at the same site is detected by equality of those two arguments, so the site condition is necessary for equality against all unrestricted tests. In the exact shared frame coordinates every residual incidence twist can be taken to be the identity.

For fair signs, expanding a scalar function on independent incidence signs **before** tying gives the difference
$-2\sum_J \widehat F(J)$ over the subsets having even degree at every site and negative twist product. Row parity is a further condition only if the whole factor is row-even. Two reads of one frame in $F=1+\alpha\eta_1\eta_2$, $0<\alpha<1$, give $1+\alpha$ against $1-\alpha$ if just one copy flips. The centered oscillations are zero and the expectation difference is $-2\alpha$. A bound by only pairs of centered factors misses even this single positive factor. It is a counterexample to inconsistent incidence registration. It does not occur under the single shared translation above.

**Missing predecessors and negative tests.** To see precisely what omission invalidates, take a two-pass program with hidden boundary bit $b$ and identical visible raw edge $I$. The first pass writes $(-I)^b$, the next copies that value. Or take an unchanged predicate at a hidden neighbor, returning $I$ if true and $-I$ if false. Two completions of the visible data give traces $2,-2$ in each example. These finite dependency examples show that visible data alone cannot certify a general program. They make no assertion that a particular original finite net changes index. A failed sufficient small-plaquette test does not force repair, and branch disagreement need not give a nonzero averaged output. This is the limitation of Candidate 160–166.

### What the repair sees at the magnetic corner

Fix an injective window containing the determination neighborhoods of all four bonds of a double-crossing square. Use the identity cover field there, with the native seam matrices of Vacuum 99–124. Take the repair cap $0<\eta<\sqrt2$ sufficiently small as in Repair 16–24,129–141. In the correct cover coordinates the raw square is $I$ and all four links are retained. In the uncorrected representative coordinates the raw square is $-I$. A $1/C_0$ fit on a closure containing that square would force chord at most $4/C_0$ by telescoping. It fails for $C_0>2$. The actual repair output in those coordinates has plaquette $R$ with $\|I-R\|<\eta$ for every instruction. If the central conversion is postponed until after repair, the converted square is conjugate to $-R$. Its trace is negative since $\operatorname{Tr}R=2-\|I-R\|^2>0$. The correctly ordered output has trace 2. Thus even the sign of the **repaired** plaquette trace separates these two orders of operations.

There is also a detector before any late conversion. At least one of the four uncorrected bonds must have been replaced to meet the cap. In framed coordinates every such replacement belongs to the finite set of possible net differences for its cell and orientation (Repair 107–127). For the correct flat input each retained framed bond is $g_x g_y^{-1}$, with distinct endpoints and atomless Haar law. Atomlessness follows by translating a hypothetical atom to arbitrarily many distinct points. The event that some one of the four framed bonds lies in its finite replacement set has probabilities zero and one respectively. This uses the original independent frame law before weighting. It does not assume independence of the four bonds or of the selected net index from the frames. Neither argument asserts a different output merely because an unrelated predecessor was omitted, as proposed in Candidate 160–166. Both compare a particular incorrect implementation with the prescribed cover computation.
## 4. Quantitative comparison on the undivided law

For a bi-invariant chord, fix $k$ and reconstruct $h$ by the route formula even if the tests fail. Define

$$
 d_e=\delta(H_P(e),kH_A(e)k^{-1}).
$$

Multiplying the two local matrices by the same route factors gives $\delta(P_e,h_xA_eh_y^{-1})=d_e$. Induction on the word gives at most $\sum_{e\text{ visited}}d_e$, with multiplicity and zero cost for tree steps. This proves `edge_defect` and `walk_bound`, including when a pulled-back adjoint chord is zero on central signs. On a class-invariant $K$-Lipschitz closed read the error is at most $K$ times this sum plus any separate input residual (`closed_read`). No uniform Lipschitz bound is asserted for a selector jump.

For the grouped extension of Integrand 119–141, factor only common, key-identical initial and final strings. Write $D=A(X-Y)B$, $E=X-Y$, $R_r(E)=f(\|E\|_{\rm HS}/r)E$, with $0\le f\le1$ and $f=0$ from 2. Then $R_r(D)=A R_r(E)B$ and $\|R_r(E)\|_{\rm HS}\le2r$. Its radial derivative has norm at most $K=1+2\|f'\|_\infty$. Telescoping in the aligned frames bounds the difference by

$$
 \min(K\|E'-E\|_{\rm HS},4r)
 +2r\big(\|A'-A\|_{\rm op}+\|B'-B\|_{\rm op}\big).
$$

Here the non-tree word bounds can be used on the two trunks. An internal common subword cannot be moved to an endpoint by commutation. A derivative hitting the core does not inherit the zeroth-order $2r$ factor. Keep the actual hard arguments fixed and use the original derivative bounds in this case. This gives the use of Trunks 15–39 at the level of an individual actual read.

Let $P,A$ now stand for Banach-valued conditional outputs on the same measurable record space with undivided nonnegative densities $p,a$ relative to $\lambda$. Put all original likelihoods and compensation in exactly once. Sign-dependent selection cannot be conditioned away with an assumption of fair signs. If the programs admit an incidence comparison put the twisted mean difference and the residual into $E\ge\|P-A\|$. Without such a comparison take $E=\|P\|+\|A\|$. For $0\le m\le\min(p,a)$ the exact identity is

$$
 pP-aA = m(P-A)+(p-m)P-(a-m)A .
$$

Thus a pointwise bound is $mE+(p-m)\|P\|+(a-m)\|A\|$. It is affine in $m$ and minimized at $m=\min(p,a)$ if $E\le\|P\|+\|A\|$, otherwise at zero. This optimizes the split bound, without claiming optimality among all couplings. At exactly matched outputs and $E=0$ it is $|p-a|\,\|A\|$. At unmatched records it is the full sum of weighted norms. Integrate this price using the Bochner triangle inequality. [Undivided](../XuGap/Sprint18Undivided.lean) checks this with integrability of both original terms and the final price. A one-point space with $P=A=1,p=2,a=1$ shows why identical programs alone cannot pay the density term. No vacuum division is used.

## 5. All starting levels and all finite depths

Let $f_i\ge0$ bound the **total** local price in the current units and let $B_i\ge0$ be the true one-step amplification bound. For $e_N\le f_N$ and $e_i\le f_i+B_i e_{i+1}$ the tight nonnegative envelope is

$$
 C_{s,m}=\sum_{j=0}^{m}\left(\prod_{i=0}^{j-1} B_{s+i}\right) f_{s+j},
 \qquad m=N-s.
$$

Equality is attained by saturating this scalar recurrence. The term $j=m$ includes the bare endpoint. An already extracted scalar is taken out once. For a proposed budget $R_s$, **the precise threshold on this envelope** is

$$
 (\forall s,m,\ C_{s,m}\le R_s)
 \quad\Longleftrightarrow\quad
 \exists W,\quad 0\le W_s\le R_s,\quad f_s+B_s W_{s+1}\le W_s
 \ \text{for every }s .
$$

Sufficiency follows by induction. Necessity uses $W_s=\sup_m C_{s,m}$, treating $B_s=0$ separately. These are `cost_sum`, `recurrence` and `budget_iff` in [AgeBudget](../XuGap/Sprint18AgeBudget.lean). The equivalence applies to the nonnegative majorant, not to the norm of an underlying signed sum. If the envelopes vary with the regulator, either take common dominating $B,f$ first or apply the finite-depth estimate separately with common constants. A supremum formed by mixing different physical histories need not be a sharp bound for any one history.

Take $t_s=c'T_s\ge8$, $t_{s+1}\ge3t_s/2$, $B_s\le\exp(t_s/8)$. Then $B_s\exp(-t_{s+1})\le\exp(-t_s)/2$. Thus $f_s\le\exp(-t_s)$ gives $C_{s,m}\le2\exp(-t_s)$ for every depth. If the source cost includes a polynomial also at birth, $f_s=B_s\exp(-2t_s)$ suffices. Choose $c'$ at most half the available rate and delay until the polynomial test holds. For the original $x_s=x+s\ell$ this can be made uniform over $s$. Indeed $T_s\ge(3/2)^s T_0$, while $\log x_s\le\log x+s\ell/x$ and $\sup_s s(2/3)^s$ is finite. Pair (1) gives $T_0/\log x\to\infty$. This proof also works at ratio $3/2$, where the bound $\sum_{i=s}^j T_i\le2T_j$ does not follow from the ratio alone. At that ratio the geometric constant is 3. See `exp_step` and `inclusive_birth`.

Apply the same half-reserve test to $2V_s\exp(-t_s)$ with $V_{s+1}/V_s=L^4\le\exp(t_s/8)$ after the fixed delay. The total scalar cost starting at $s$ is at most $4V_s\exp(-t_s)$ (`scalar_volume`). `undivided_ages` passes the integrated price through the actual downward inequality on the finite interval. For the one-mark direction the estimates must be in the units $a_0^4 L^{-99s/100}$, including the bounded change of units. For a joined pair the original separated parent cover must be retained before scalar extraction (Pair 199–222). None of these estimates can be applied with an arbitrary relevant transport replaced by a contraction.

**Two failures of a proposed necessity claim.**

* A local, nonwinding error as small as $\exp(-2t_s)$ is allowed by the same theorem. Its location alone cannot force failure. Conversely at fixed logarithmic amplification $\alpha>0$ and $f_i=\exp(-\alpha i)$ the cost is exactly $(m+1)\exp(-\alpha s)$, so even matching the per-step exponential loss is insufficient.
* In Components 417–452 the seed gain counts distinct charged seeds under the joint estimate of Regions 287–312. At fixed $x$, $S_{x_j}^2=\exp(2(\log\log(x+j\ell))^2)=o(j)$. For a single such suppression at every level, the allowed saturated recurrence with $B=e^\alpha>1$ has a last term $\exp(j\alpha-cS_{x_j}^2)$ tending to infinity. `final_term` even gives the lower bound $1+j\alpha-cS_{x_j}^2$ for this envelope. The zero error also satisfies the same **upper** recurrence. The bound cannot decide the actual signed source error. Multiplying a seed gain once per repeated read would have no justification.

## 6. What remains to register

To apply the test to a selected regulator, supply the complete pre-collapse paths, common lift and overlapping tag keys for the actual marked, unmarked and held low-order derivative records, the matching exogenous windows and the correct representative or cover convention for every selector. Verify the true primitive stationary, Gaussian, root/hit and marked norms and the total unmatched price in the same fitted units, including the bare endpoint. The selected physical history must also supply the actual Band/graph/sample data, shared compensated marked and vacuum sources and ordered cutoff/period binding. No such regulator-wide table is inferred from these tests. No defect of the original cover prescription is alleged.
