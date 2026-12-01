# Spatial decay and rooted reads from Guo's bare collar certificate

**Task:** bounded continuation of cliff40-10 / [Issue 144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/144), Wilson–Majorana C15. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro `/root`; source replay and geometry audit: `/root/repo_audit`; separate mathematical reviewer: `/root/locality_review`. These are internal AI contributions, not external human refereeing or Lean verification.

**Base:** `aac65b7e7e20d09d761487254c62fb962c06301c`. **Input:** Shaoyang Guo's [PR 160](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/160), pinned to `b6da3a80ef3bb936fe933e0d1e50b116658e8965`. The original estimate and its authorship remain Guo's. This packet derives and checks its spatial and rooted consequences without changing his files or either task's ownership.

## 1. Statement and retained scope

The bare stabilized Wilson operator is the source's `M`, at zero bare mass, with the full spinor and adjoint colour blocks. Use the same ratio-three cells, side-nine whole-cell patches, local collar lifts, compact links, and **two** holomorphic mark variables as Guo's certificate. The static adjoint plaquette bound and combined direct/inverse mark increment are

\[
\delta\le\frac{2668113}{10^{13}},\qquad
\mu\le\frac{2}{10^9}.
\]

All power-series norms below sum every coefficient in these same two variables at half their certified outer radii. No independent mark family, larger analytic radius, or physical source restriction is substituted. The field and source definitions of the original construction are unchanged; the result concerns its bare inverse supplier only.

Work on a finite rectangular periodic lattice with each period divisible by three and at least twelve; the temporal period is also even, as in the original thermal prescription. Every side-nine patch and its one-hop collar must have the source's injective lift and the prescribed spin transport across a thermal seam. Only these individual patches need injective lifts: the complete inverse walks may wind around the torus, and the distance and footprint inequalities still use the periodic metric and the actual site union. The estimates also hold away from a seam when only the seam-free input is used. This is not an assertion for an arbitrary boundary truncation or a generated next-scale operator.

Let `sep(x,y)` retain the original maximum-coordinate lattice distance. For each inverse-walk term, retain the **union of all of its patch and collar site reads**, including intermediate sites. Weight its coefficient by

\[
\left(\frac{1000001}{1000000}\right)^{\text{number of sites in that union}}.
\]

Then the sum of these weighted absolute site-block contributions from `y` to `x` is bounded by

\[
\boxed{
\frac{250000000000000000}{1439949099501}
\left(\frac{99}{100}\right)^{\operatorname{sep}(x,y)}
<180000\left(\frac{99}{100}\right)^{\operatorname{sep}(x,y)}.}
\tag{1}
\]

Consequently the same bound holds for the coefficient norm of the actual bare inverse block. The constants are independent of the lattice periods under the stated geometric hypotheses. The union-weighted sum is stronger than just a bound on its net matrix coefficient, since it retains absolute contributions before cancellations.

This small, explicitly chosen site-cardinality price is an **auxiliary bare-kernel norm**. It has not been identified with the original W5 cover, polynomial-direction, anchor, forced-restoration and physical-source price. Actual conditional-gauge integration and C15 remain open.

## 2. Exact input from Guo and the patch geometry

The source's nonnegative residual majorant is `A`; its positive residue-periodic right and left weights are `w` and `v`. Their integer representatives, including all 81 residues, are in `identity_fold_and_weights.json`. Guo's refinement proves

\[
Aw\le\frac9{10}w,\qquad
v^T A\le\frac9{10}v^T,
\qquad
\frac{\max v}{\min v}
=\frac{53151840787}{36195923237}<\frac32.
\tag{2}
\]

Here `A` denotes the actual full-lattice coefficient majorant; the finite certificate dominates its period-three folded rows and columns even when the compact background is nonconstant. The comparison is entrywise. Independent local gauge frames are used only to establish invariant block-norm bounds and do not delete any physical read.

The local inverses are assembled **by input column**: for an input in a cell's central `3^4` core, solve on its side-nine patch and extend the result by zero. Inside that patch, applying `M` gives the input. Outside it, only the one-hop Wilson collar remains; the whole-cell Gram term does not cross its boundary. Thus

\[
M\,\text{assembled patch inverse}=I-R,
\qquad
M^{-1}=\text{assembled patch inverse}\sum_{n=0}^{\infty}R^n.
\tag{3}
\]

`R` is this collar residual and `A` is its absolute coefficient majorant. The order in (3) matters. On the stated finite lattice the convergent right inverse is the inverse of the square matrix; no separate infinite-volume injectivity claim is used.

The core coordinates are `3,4,5`; the patch coordinates are `0,...,8`; an outlet has one coordinate `-1` or `9`. Hence an assembled inverse block spans at most five sites in maximum-coordinate distance, and a residual step spans at most six. The complete structural footprint of an assembled inverse block is its patch, with `9^4=6561` sites. A residual step has that patch and its one outlet, with `6562` sites. Each outlet has exactly one neighbour in the patch. The shortest-path transports in `Q` stay in their full cells, so these are safe supersets of the bare reads.

Successive factors share their contracted site. Their footprint union is therefore connected. Its cardinality is at most the sum of the occurrence cardinalities, including when sites are revisited. This proves that pricing each occurrence separately is an upper bound on the union price, rather than an assumption about disjoint supports.

## 3. Paying distance and the complete bare footprint

Multiply every residual entry by `(100/99)^sep` and by its footprint factor. The two weighted contraction ratios are at most

\[
\frac9{10}\left(\frac{100}{99}\right)^6
\left(\frac{1000001}{1000000}\right)^{6562}.
\]

For integer `n` with `n<1000000`, the binomial coefficients satisfy `binom(n,k) <= n^k`. Summing the geometric series gives the exact upper bound

\[
\left(1+\frac1{1000000}\right)^n
\le\frac{1000000}{1000000-n}.
\]

Consequently

\[
\begin{aligned}
\frac9{10}\left(\frac{100}{99}\right)^6
&=\frac{100000000000}{104608905489},\\
\frac9{10}\left(\frac{100}{99}\right)^6
\left(\frac{1000001}{1000000}\right)^{6562}
&\le\frac{50000000000000000}{51961230925590591}
<\frac{97}{100},\\
\frac{97}{100}
-\frac{50000000000000000}{51961230925590591}
&=\frac{40239399782287327}{5196123092559059100}>0.
\end{aligned}
\tag{4}
\]

The distance factor is submultiplicative by the triangle inequality. The union factor is submultiplicative by the footprint argument above. Thus both remain valid for each complete walk and its coefficient convolution. Summing the residual series costs at most `100/3` in either frozen weighted norm.

## 4. Paying the assembled patch inverse

Use the source's constants `K=31/100` and `D=19577/100000`. The compact side-nine inverse has every site block bounded by `K`. With the source's marked operator increment

\[
d=8\mu+(1+\mu)^8-1,
\]

the resolvent identity and endpoint estimates bound the marked difference by `K d/(D-d)`. The sum of positive-degree two-variable Cauchy coefficients at half radii costs exactly `3`. Therefore its complete two-variable coefficient block majorant obeys

\[
K\left(1+\frac{3d}{D-d}\right)<\frac13
\quad\text{at}\quad\mu=\frac2{10^9}.
\tag{5}
\]

Each assembled inverse column has at most `6561` sites. Define the inherited left-weighted column norm explicitly by summing a block in row `x`, column `y` with multiplier `v_x/v_y`. By (2), (5), its distance- and footprint-paid norm is bounded by

\[
\begin{aligned}
\frac{6561}{3}\frac32
\left(\frac{100}{99}\right)^5
\left(\frac{1000001}{1000000}\right)^{6561}
&\le\frac{6561}{2}
\left(\frac{100}{99}\right)^5
\frac{1000000}{993439}\\
&=\frac{5000000000000000}{1439949099501}.
\end{aligned}
\tag{6}
\]

Multiply (6) by `100/3` for the residual series and by `3/2` to remove the endpoint weight. Dividing by the paid distance factor gives (1). This calculation includes the assembled inverse and does not mistake a bound on the residual series for an inverse bound.

## 5. A rooted-read sum with no volume factor

Retain the source's `J_x`: the submajorant of residual transitions whose **complete** patch-plus-outlet footprint contains the specified site `x`. In this section all matrices already carry the distance and occurrence-footprint factors of Section 3. `v` and `w` are extended periodically across the finite lattice; the normalizing sum below is over one set of 81 residues.

A fixed site is contained in `81` translated side-nine patches and in at most `108` additional potential collars. Thus at most `189` input patches contribute. Summing the left-weighted transition bound first, rather than counting all outlet labels with unit weight, yields

\[
v^T J_x w\le 189\frac{97}{100}
\sum_{b\in\{0,1,2\}^4}v_b w_b.
\tag{7}
\]

Each marked occurrence in a residual walk is bounded by

\[
\begin{aligned}
\frac{v^T(\sum_{p\ge0}A^p)J_x(\sum_{r\ge0}A^r)w}
{\sum_bv_bw_b}
&\le 189\frac{97}{100}\left(\frac{100}{3}\right)^2\\
&=203700.
\end{aligned}
\tag{8}
\]

A path with several occurrences at the root is counted several times, which only increases the upper bound. This is a structural read statement, not a derivative bound for an unpaid new gauge direction.

For the **complete inverse** in (3), hits in the first assembled inverse factor must also be included. Their patch incidence is `81`; the subsequent residual hits use (8). Dividing by `sum_b v_b w_b`, the total is bounded by

\[
\begin{aligned}
\frac{5000000000000000}{1439949099501}
\left[81\frac{100}{3}
+189\frac{97}{100}\left(\frac{100}{3}\right)^2\right]
&=\frac{344000000000000000000}{479983033167}\\
&<720000000.
\end{aligned}
\tag{9}
\]

The first term prices a root in the assembled inverse; the second prices a root in a residual factor. Omitting the first term would not establish an inverse rooted-read bound. Neither expression contains a volume factor.

## 6. Reproduction, attribution and next estimate

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/10/guo_collar_locality/verify.py
```

The standard-library checker re-evaluates Guo's compact correction against every entry of the frozen `81 x 81` fold and both integer weight vectors using exact fractions. It verifies the scalar diagonal estimate, compact perturbation envelope, original ratio bound, all distance/support constants, incidences, and endpoint weight removal. It does not replace the analytic arguments explaining why those finite quantities dominate the actual operator.

The separate replay receipt records a full independent rerun of Guo's `81 x 4` patch solves, integer residual checks, collar-norm certificates and curvature refinement. Its regenerated identity NPZ matched Guo's original Git blob exactly. The proposed floating solves only generate candidates; the recorded certification uses integer residuals and rational inequalities. No claim of a new Lean declaration or build is made.

Pinned sources:

- [Guo's collar proof and generator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b6da3a80ef3bb936fe933e0d1e50b116658e8965/n1/research/cliff40_20261126/10/independent_w2_collar_review).
- [Latest curvature and endpoint estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b6da3a80ef3bb936fe933e0d1e50b116658e8965/n1/research/cliff40_20261126/10/independent_w2_collar_review/local_curvature_radius.md).
- [Complete bare footprint enumeration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b6da3a80ef3bb936fe933e0d1e50b116658e8965/n1/research/cliff40_20261126/10/independent_w2_collar_review/hit_footprint.md).
- [Original stabilized Wilson operator and complex-mark conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md).
- [Actual W5 marked-activity contract](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md).

**First unpaid estimate:** construct the exact normalized conditional chart with the physical Pfaffian, all retained and external sources and nonlinear score contacts, and show that its supported activities satisfy the original W5 price on an admitted gauge/mass history. The present constants only pay the bare walk's geometric site reads and its two inherited marks. The physical source family has not been replaced by the walk expansion. B08, C14 and C15 statuses and the official Wilson score remain unchanged.
