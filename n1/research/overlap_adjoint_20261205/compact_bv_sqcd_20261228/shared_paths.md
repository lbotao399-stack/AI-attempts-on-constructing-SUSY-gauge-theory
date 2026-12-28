# Joint total variation for several shared paths in the interacting SU(2) calculation

We upgrade the fixed adjoint tensor estimate of [Layers (1)](../overlap_breaking_rays_layers_dec28.md) to **arbitrary joint bounded Borel readings of the group products**. They may share bonds with either orientation, with an arbitrary number of turns. The limit replacement uses one independent Haar product per distinct nonempty signed row, with equal products kept equal. Empty slots are deterministic. We retain the full measured history outside the selected bonds, the initial microscopic marks, all output fermion coordinates at the fixed retained level and the original normalization.

The result below is **conditional on the same original estimates**. The new argument after their use is a finite comparison. The key high-frequency step is a product of first derivatives on different blocks, estimated by a signed sum of local gauge derivatives. Using the sum of the absolute single-link costs would lose a power of the inverse coupling.

## 1. Scope and inputs

Use the main revision `ca2446dc` of 28 December 2026, including [PR 1198](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1198). Use the massless $SU(2)$ adjoint Majorana half-overlap on periodic links with four antiperiodic spin axes, the original positive exponent, fixed collar, all saturations, no imposed center twist and one original division. Keep the increasing schedule, its delay requirements and the hypotheses on the selected period and coupling, including the cited [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`, sections 7–16 and 118–120 as used there. This argument does not replace any interacting estimate by the weak sequence in [singlets](singlets.md).

Here are the precise local inputs and notation. Keep the period $d$, the retained level $t$ and the bound on the number of original centered slots $I$ fixed. Put $a=a_N$, $y=x_N$, $\beta=\beta_{\rm bare}\asymp y$, $S_N=\exp((\log\log y)^2)$ and $H_0=\lceil y^4\rceil$. In particular $\log(1/a)=O_d(y)$. All constants denoted by $C_j$ below (including reciprocals of positive chart rates) cost $y^{o(1)}$ per use under the delay at $j=J_N$. Constants fixed at $d,t,|I|,k$ can be arbitrarily large.

1. Use [Passage (1)–(2)](../overlap_microscopic_marks_passage_dec26.md), blob `a77fcfe5a7fd0940fa4e20453389234f87b0aa31`, with [Growing groups (4)](../overlap_joint_schedule_passage_dec26.md), `38643b7d3b4d7afff33f193983795526fad3569c`, and [Source section 2](../overlap_coincident_marks_source_dec26.md), `4a7b02bd999b354ad9bae84ba4b2abece8858b4b`, for the stated $H_0$. Write $d\rho=\mathcal Z^{-1} F\,d\mu$ with $F=T_{I,t}$ the complete output ket on this history and $\mu$ the gauge and sampling law. For at most $y^2$ probes, each a unit left derivative on a separated selected bond or a prescribed event (fine flag or first-step noise), the input is
$$
        \mathcal Z^{-1}\!\int {\bf1}_{\mathcal B}
                 \|\partial_{e_1}\cdots\partial_{e_b}F\|\,d\mu
          \le C_{d,t,I} y^{|I|10^{-9}/2}\,
                  y^{-b/16} e^{-q S_N^{3/2}/2}.                               \tag{1}
$$
Here $\mathcal B$ requires the $q$ events, and the derivatives differentiate the undivided ket including all moving columns at fixed first output and choices. We use spacings above $10H_0$, with the source and window exclusions of [Layers sections 1–2](../overlap_breaking_rays_layers_dec28.md), `77801b597d00225f884e3fefb325d12a82e7ef5b`. We also use (1) with a bounded longer original list at the same sites.
2. Use [Conditional sections 1–2](../overlap_division_conditional_dec25.md), `4d84092270ce5f5e2ca81398c493a138155552e5`, and [Fourier sections 2–3](../overlap_division_fourier_dec25.md), `09baae0e88e4283b77593fab9511b444aa374ec3`. Conditional on the first auxiliary links, the other draws and choices and all microscopic links outside the selections, selected gauge links have a product law. On a successful chart each restricted law has [rotations (7)](rotations.md). Use its actual conditional mass, with the Majorana ket inside the integral. There is a smooth $0\le\chi_e\le1$ supported inside that chart, zero if the complement tests fail, equal to one through the half-radius ball on success. Failure of $\chi_e=1$ implies one of the indicated flag or noise events within the window. Its derivatives to order two and the chart conversion factors are bounded by $C_j$. The first two logarithmic derivatives of the local density relative to Haar on this support are bounded by $C_j\beta$ by Conditional (1)–(2) including the first output likelihood. This is a property of the gauge chart alone.
3. Use [Retained (1)–(2)](../overlap_division_retained_dec24.md), `59e21bc5fe4d4585840a014a9160bcfbcc16b8d2`, from [Square (1)](../overlap_division_square_dec24.md), `d9abbdc1ba3f43b8fa719d4d302433128f12b480`. For a nonnegative multiplier $W$,
$$
 \frac1{\mathcal Z}\int W\|F\|\,d\mu
 \le\sum_{A\subset I}\left(
   \frac{\int W P_t(A)d\mu}{\mathcal Z}
   \frac{\int W P_t(I\setminus A)d\mu}{\mathcal Z}
                                  \right)^{1/2}.                           \tag{2}
$$
The positive $P_t(A)$ is a **linear** fixed evaluation of $T_{I',t}$ for the doubled selected chiral list. The evaluation norm is $2^{3V_t}$, fixed here. Expand a fixed nonchiral slot into chiral coordinates first. The two evaluations keep both full output sums on the same history. No configuration-wise denominator occurs.


## 2. Statement and placement

Use at most $k$ oriented coordinate-monotone paths of [Layers section 1](../overlap_breaking_rays_layers_dec28.md), with its lift and periodic margins. Orient them for a chosen axis so that the layer order is nondecreasing. Restore inverses on the resulting variables as needed. In the interval under study use the reduced signed rows $S$ of [rotations section 1](rotations.md#1-the-subgroup-seen-by-the-measurement). Write $T\in SU(2)^s$ for the group products on the $s$ distinct nonempty classes and $r=\operatorname{rank}_{\mathbb R}S$. A layer subinterval is **spanning** when its columns span the same real space. Assume the interval has at least $\lceil y^9\rceil$ disjoint spanning subintervals, with $r>0$.

**Theorem.** One can select bonds by geometry alone, leaving as $D$ all the conditioned arguments of input 2 excluding those bonds. For every fixed $P>0$,
$$
  \left\|(T,D)_*\rho-dh^{\otimes s}\otimes D_*\rho\right\|_{\rm TV}
                  \le C_{P,d,t,I,k}\,a^P ,                                   \tag{3}
$$
where $dh$ is probability Haar. Variation integrates the Hilbert norm of the retained vector. Thus one may test with any bounded Borel row depending jointly on all these group products and the complement. The selections can depend on the positions of the fixed original slots and the fixed excluded windows. As in Passage, no additional reading of the selected variables through $D$ is allowed. Equal rows, empty slots and the original orientation are restored by pushforward.

Choose
$$
      B=\lceil y\rceil\ \text{blocks},\qquad
          M=\lceil y^{9/8}\rceil\ \text{rounds per block}.                     \tag{4}
$$
In each round choose $r$ independent columns successively, using a fresh spanning subinterval at every choice. This works by extending the span one vector at a time, even when the different subintervals have different column sets. Leave at least $\lceil400H_0\rceil$ unused spanning subintervals between choices. Skip the prohibited enlargements of the fixed windows as in Layers section 2. These cost $O(1+H_0)$ per window and the remaining count needed is $O_k(y^{6+1/8})$. The gaps of half-integer layers and the lift margin give the required physical spacings. Split by consecutive layers so that every block and round has its own interval including intervening fixed rotations. The paths factor simultaneously in this order. Each selected bond is used at most once per path. No block reads another block's selected links when the complement is held fixed.

The proof has two estimates. At low group frequencies we use the mean and derivative calculation on each block. At high frequencies we differentiate a whole product through many of its bonds. This requires a lower bound for the matrix of those derivatives on enough blocks. We first justify the lower bound against the **absolute** ket by (2).

## 3. Low Fourier orders and a reusable local estimate

Use product irreducibles $R=\bigotimes_{i=1}^s R_{n_i}$ of $SU(2)^s$ with dimensions $n_i$, and $n=\max n_i\ge2$. In the metric of [Rotation](../overlap_breaking_rays_rotation_dec28.md), $-\operatorname{tr}(XY)/2$, the generators have operator norms at most $C_k n$ on unit directions and the negative Casimir is $\lambda_R=\sum_i(n_i^2-1)$. These follow by the weights $n_i-1,n_i-3,\ldots,1-n_i$ in a circle and conjugacy, as in Fourier. Use the following estimate also for any collection of disjoint subintervals, each containing at least $m_0=\lceil y^{1+1/32}\rceil$ complete rounds. One may take different nontrivial irreducibles on them, of maximum factor dimension $n\le y^{1/128}$. Allow products of their matrix entries or ordered operator products with intervening contractions of norm at most one independent of the selected variables in those subintervals.

For one such interval separate success of all its selections from failure. On success use the normalized chart laws. By [rotations (5)](rotations.md) the mean per complete round has norm at most $1-c_j/\beta$ since its columns span, the semisimple subgroup in (1) there is all of $SU(2)^s$ and the product minorant has radius $c'_j/\sqrt\beta$. Every round has this same subgroup. In the ordered product replace rounds by their means from the beginning up to a first centered difference, leaving later factors unmodified. Telescope inside that round over at most $k$ bonds by [rotations (8)](rotations.md). Each derivative multiplier costs $C_j n/\beta$ before the preceding mean norms. Summing the norm bound for all positions costs at most $C_j n/c_j$. The all-mean term costs at most $\exp(-c_j m_0/\beta)$, which is smaller than any fixed inverse power of $y$ after delay. This argument uses operator norms, with no dimension factor per multiplication. Failure costs a sum of at most $C_j k M$ indicators of the events in (1) for an interval within a block. Restore the successful masses before using (1).

Consequently each of $b$ disjoint such intervals (one per chosen block) contributes at most
$$
        e^{-c_j m_0/\beta}+C_j n\,y^{-1/16}
                       +C_j k M e^{-S_N^{3/2}/2}
                                 \le y^{-1/32}                               \tag{5}
$$
to the bound after the common $C_{d,t,I} y^{|I|10^{-9}/2}$ in (1), absorbing $1/c_j$ into $C_j$ here. To verify multiplication of the bounds, expand the choices of first differences and failures. At most one derivative or one event is needed per chosen block. Chart multipliers and failure tests of that block are fixed on the other selected variables. Use (1) on each list and then sum the deterministic norm bounds, keeping the preceding mean powers. One may also require a single separately specified event on each of some other blocks, at its cost in (1). All counts here are at most $B<y^2$. The same estimate applies to a ket with a fixed doubled list as in (2).

For the product $R(T)$ this gives Fourier entry measures on $D$ bounded in variation by
$$
            C_{d,t,I} y^{|I|10^{-9}/2} y^{-B/32},
                    \qquad 2\le n\le y^{1/128}.                              \tag{6}
$$
All statements through (6) use the signed integral. We will not use (6) directly under an absolute value of the ket.


## 4. Full derivative rank on enough blocks

In a single block write $V\in SU(2)^s$ for the tuple of subproducts, with all prefixes **restarted at the beginning of this block**. Use an orthonormal basis of $\mathfrak{su}(2)^s$ with $h=3s$ coordinates. For a selected link $e$ let $\partial_{e,a}$ vary that link by left multiplication in the three unit directions. Let $D_e$ be the $h$ by $3$ matrix with columns $(\partial_{e,a}V)V^{-1}$. In slot $i$ its $3$ by $3$ block is zero if absent, otherwise $S_{ie}\operatorname{Ad}(L_{ie})$. Here $L_{ie}$ is the product preceding the link on that slot for forward use, and includes the inverse link itself for backward use. This left logarithmic convention, unlike the right logarithm of [Rotation (3)](../overlap_breaking_rays_rotation_dec28.md), makes $D_e$ depend only on this and earlier selected links in the block. Both $D_e$ and each of its first two derivatives in any one selected link have bounded norm, independently of the length of the prefix.

Form the two symmetric $h$ by $h$ matrices and a deterministic diagonal reference
$$
   A=\frac1M\sum_e\chi_e D_e D_e^T,\qquad
   A^0=\frac1M\sum_e D_e D_e^T,\qquad
   \Lambda_{ii}=\frac1M\sum_e S_{ie}^2 I_3,\quad\Lambda_{ij}=0\ (i\ne j).
                                                                            \tag{7}
$$
Every diagonal block of $A^0$ is exactly $\Lambda_{ii}\ge I_3$ by spanning in each round. Their sizes are bounded by $k$. Pick a smooth cutoff $0\le b(A)\le1$ equal to one for $\|A-\Lambda\|_{\rm HS}\le1/4$ and zero for $\|A-\Lambda\|_{\rm HS}\ge1/2$. The product $b(A)A^{-1}$ extended by zero has fixed bounded derivatives as a matrix function on this domain. Link derivatives of $A$ and of this product cost at most $C_j$ for one link, by (7), even if that bond affects every later prefix.

Use a subscript $\ell$ for a block. For any specified subset $J$ of blocks,
$$
 \frac1{\mathcal Z}\int \prod_{\ell\in J}(1-b(A_\ell))\,\|F\|\,d\mu
             \le C_{d,t,I,k} y^{C_I} y^{-|J|/64} .                            \tag{8}
$$
Here and below the exponent $C_I$ is fixed. To prove (8), dominate $1-b(A)$ by
$$
         C_k\left(\sum_{e\ {\rm selected}} {\bf1}_{\chi_e\ne1}
                        + \sum_{i\ne j}\|(A^0)_{ij}\|_{\rm HS}^2\right).
$$
This is a nonnegative majorant. Use (2) with its product before expanding any entries. For the resulting **linear** integrals either retain an event in a block, replacing its indicator by the sum of the allowed event indicators by positivity, or expand one off-diagonal square. In that square there are two positions $e,f$ with coefficient of absolute value $M^{-2}$. The count with the two positions fewer than $m_0+2$ rounds apart is at most $C_k M(m_0+2)$, giving a cost $O_k(y^{-3/32})$. Each matrix coefficient is bounded there.

For the other pairs order the two positions, say $e$ before $f$. Select an interval of at least $m_0$ whole rounds strictly between them. The earlier prefix contains none of it. The later factor is an entry of
$$
                 S_{if}S_{jf}\operatorname{Ad}(L_{if})
                                      \operatorname{Ad}(L_{jf})^T .
$$
It reads the interval exactly once on each of the two slots with their actual orientations. With fixed surrounding products it is a bounded sum of entries of the interval representation adjoint on $i$ times adjoint on $j$. This is a nontrivial irreducible of the **product** because $i\ne j$, even if parts of the paths coincide. The complete rounds distinguish the two classes. Hence (5) gives the gain $y^{-1/32}$ on each such block at fixed $e,f$. Restoring both sums costs only a fixed multiple since there are at most $kM$ selected positions. An event block costs $C_j M e^{-S_N^{3/2}/2}$. These choices can be combined over all blocks in $J$ by the last part of section 3, also for the doubled lists in (2). Summing the alternatives and fixed color multiplicities costs at most a fixed power per block, absorbed in the weakened exponent $1/64$. The output evaluation is made just once in each linear integral. Taking the square roots in (2) proves (8).

Let $\Psi$ be the sum of products of the $b(A_\ell)$ and $1-b(A_\ell)$ over choices having at least $B/2$ factors of the first type. These products are nonnegative and $0\le\Psi\le1$. Equation (8) and the $2^B$ bound give
$$
                  \|(1-\Psi)\rho\|_{\rm TV}\le C y^{C_I} y^{-B/256}           \tag{9}
$$
after delay. The same error bounds the two marginal replacements in (3) separately. In particular (6) still holds for $\Psi\rho$ with the weaker error (9). We have removed a small mass **once**, before summing Fourier coefficients.


## 5. Averaging the score before taking its size

Fix the complement in a block. Denote the conditional Haar density of a selected link by $p_e$. Only its restriction to the support of $\chi_e$ is used for differentiation. Define an $h$-vector $Z_e$ by
$$
 (Z_e)_u=\sum_{a=1}^3 p_e^{-1}
                 \partial_{e,a}(p_e\chi_e D_{e,ua}),\qquad
                 Z=M^{-1}\sum_e Z_e .                                        \tag{10}
$$
Set $Z_e=0$ off the successful chart or when its complement requirements fail. Equivalently (10) is the undivided identity after multiplication by $p_e$, using the smooth cutoff inside the chart. There is no logarithm at a zero and no derivative of a hard test. Haar divergence of each unit frame field is zero. From input 2, $\|Z_e\|+\|\partial_{e,a}Z_e\|\le C_j\beta$ and, more importantly, a partial sum through positions **strictly preceding** $e$ is independent of the variable at $e$.

For any differentiable vector $Y$ on this block (only on the tested charts is required), the conditional product integral satisfies
$$
 \int(1+\|Z\|)\|Y\|
 \le C_j\left[
   (1+\beta/M)\int\|Y\|
       +\frac1M\sum_{e,a}\int\|\partial_{e,a}Y\|\right].                      \tag{11}
$$
To see this put $\varphi(x)=\sqrt{1+\|x\|^2}$ and telescope it over the ordered partial sums of $Z$ starting at zero. The increment $z=Z_e/M$ at partial sum $x$ is bounded above by
$$
          \nabla\varphi(x)\cdot z+C\,\nabla\varphi(z)\cdot z .
$$
Indeed the remainder is at most $\min(\|z\|^2/2,2\|z\|)$ by the Hessian and gradient bounds. Integrate the linear term against $\|Y\|$ by (10), transferring the derivative only to $\|Y\|$, since $x$ has no dependence on this link. The multiplier is bounded by $C_k/M$. In the second term do the same. A derivative of $\nabla\varphi(z)$ costs $C_j\beta/M$ and the other term has the same derivative cost on $Y$ as before. Use a smooth approximation to the Hilbert norm with gradient bounded by one, then pass to the limit. Summing over at most $kM$ positions proves (11). The argument is valid with other nonnegative multipliers independent of this block.

In particular (11) can be applied successively on **different** blocks to a product of the $1+\|Z_\ell\|$. At each step the argument $Y$ is a derivative of $F$ on the previously processed, disjoint blocks, not a higher derivative of $\|F\|$. Thus each block contributes either a bounded $C_j(1+\beta/M)$ or a sum of first derivatives with individual coefficients $C_j/M$. The integrated bound (1) applies to each resulting mixed list. The preliminary summation of signed divergences in (10) is essential. A triangle inequality on the single-link scores, even a typical $O(\sqrt\beta)$ bound, would not give (11).

## 6. High group frequencies

Fix one term of $\Psi$ with $b\ge B/2$ good blocks. In such a block let $t_u$ denote the $h$ unit generators of the product Lie algebra. On the support of $b(A)$,
$$
 \begin{aligned}
 \partial_{e,a}R(V)&=\sum_u D_{e,ua}\,dR(t_u)R(V),\\
 b(A) R(V)&=-\frac1{\lambda_R}\sum_{u,v}dR(t_u)\,
    [b(A) A^{-1}]_{uv}
          \frac1M\sum_{e,a}\chi_e D_{e,va}\partial_{e,a} R(V).
 \end{aligned}                                                               \tag{12}
$$
This is the Casimir identity, since (7) contracts the two copies of $D$. It extends by zero with the cutoff. Integrate by parts in (12), using the original conditional gauge law. Other blocks' matrices, chart criteria and cutoffs are fixed. There are three types of terms.

* The derivative hits the ket. This gives $C_j/(nM)$ per derivative on a specified link and direction since $\|dR(t_u)\|/\lambda_R\le C_k/n$.
* A derivative of $b(A) A^{-1}$ costs $C_j$. After summing the average over positions this gives $C_j/n$.
* When the derivative hits $p_e\chi_e D_{e,va}$, keep the full sum in (10). The remaining matrix factors for this term do not depend on which link is being summed. The cost is $C_j\|Z\|/n$.

Use (12) once in each good block before estimating the ordered operator product. The bad blocks have norm at most one. The coefficients in the last two terms of a good block are held fixed in every other one. After taking norms use (11) in the score blocks. This produces at most one ket derivative per good block as above. Summing (1) with the $1/M$ weights costs at most $C_j$ per such block, since $\beta/M$ is bounded and $\sum_{e,a}1/M\le3k$. All frame sums have fixed dimension. The step uses the norm of the full matrix product without paying the representation dimension at each of the $b$ multiplications. Thus each Fourier entry on $D$ of $\Psi\rho$ for $n>y^{1/128}$ has variation at most
$$
         C y^{C_I}\, 2^B (C_j/n)^{\lfloor B/2\rfloor}.                         \tag{13}
$$
Here $C_j=y^{o(1)}$, so $C_j/n<1$ throughout that range eventually. An arbitrary norm-one test on the retained vector depending measurably on $D$ was allowed in the integration by parts. No derivative acts on this test.

## 7. Fourier inversion and the path reduction

The constant coefficient cancels for $\Psi\rho$ minus the product of its complement marginal and Haar. There are at most $n^s$ product irreducibles with maximum dimension $n$ and each costs at most $n^{3s}$ in inversion, including matrix entries and the dimension factor. Below $y^{1/128}$ the estimate (6) with (9) therefore costs at most a fixed polynomial in $y$ times $y^{-B/256}$. Above this threshold sum (13) against $n^{4s}$, giving at most
$$
 C y^{C_I}2^B C_j^{\lfloor B/2\rfloor}
                    (y^{1/128})^{4s+1-\lfloor B/2\rfloor}
       \le C y^{C'_I} y^{-B/512}
$$
after increasing the onset. These absolutely summable inverse series give the desired vector measure: test on each measurable subset of $D$ and against matrix coefficients on the compact group, then use their density in continuous functions. This is the variation argument of [Fourier section 3](../overlap_division_fourier_dec25.md). Add (9) twice. Since $\log(1/a)=O_d(y)$ and $B=\lceil y\rceil$, the resulting bound proves (3).

For an arbitrary interval the decomposition of Layers section 3 can now use **rank**. Successively take the shortest prefix spanning the current column space. If there are at least $L_0=\lceil y^9\rceil$ disjoint spanning intervals use (3). Otherwise each finished prefix before its last layer has strictly smaller rank, and so does the final remainder. Set aside each last layer. At most $L_0$ recursive parts and fewer than $L_0$ single layers occur. Induction gives at most $(2L_0+2)^{r+1}$ parts for this coordinate, with $r\le k$. On an integer layer reduce dimension as there. On a half-integer layer there is at most one bond per path. A zero-rank portion is empty. Upon reorienting, remember the inverses at restoration. Thus at fixed $k$ and dimension the number of pieces stays polynomial in $y$. Each Haar replacement can be tested against the other pieces, since they read disjoint bonds of this layer partition. The telescope also permits all preceding independent Haar draws. Errors $O(a^P)$ can absorb the polynomial count by first increasing $P$. This conclusion concerns the stated geometry and exposed data, with any originally excluded readings still excluded.

For general connected $G$, [rotations](rotations.md) proves the correct local contraction on (1) there. The interacting assertion (3) in this note uses **specifically** the adjoint $SU(2)$ estimates and their positive paired history. It is not an interacting SQCD bound. It also does not restore the deleted incidences of [Contacts (3)](../overlap_breaking_multiple_contacts_dec28.md), supply uniformity as the retained level increases, or compare the physical normalization of every microscopic SUSY contact.

## 8. Consequence for full measured variation

In [Rays on a graph (1)](../overlap_breaking_rays_graph_dec28.md), blob `ff60536f019acea0e09020f47f0f534009ff0869`, one can admit **any joint bounded Borel test** on the added monotone path products, the measured variables $W$, the allowed additional straight readings, the output and $A$. Use up to a fixed number of the added paths, now even in the fundamental group $SU(2)$, with the same lifts, cuts and margins. Keep the respective domains, normalizations and hypotheses for Frame and Columns in that statement, including the physical separation margins there. Both estimates hold unchanged. In particular the dependence on the extra paths can be discontinuous and can correlate them with the other measured products. Where a preceding estimate requires invariance at the observation level, keep that invariance.

Here is a proof spelling out where the stronger test matters.

* Keep the straight readings and individual links protected, including the axial representatives, measured grid and descents. Split each of the fixed number of nonaxial representatives into its coordinate-monotone tick path and its two or fewer connectors of at most four runs each, as in the last paragraph of section 2 of that note. Protect the connectors. Compose the test with these multiplications, inversions, subdivisions and repetitions. This preserves the supremum norm. Include the nonaxial tick paths in the **same list** as the extra paths. There is no projection on finitely many representations of the nonaxial variable.
* Use the marked integer layers of section 3 there, setting aside ends of all intersections with protected intervals. Monotonicity gives at most one interval on each line per lift. A gap traversal meeting a protected axial run consists entirely of that straight portion in the gap. Protect it as a whole. Other traversals in the gap are bond-disjoint from the protected readings. At a singleton integer layer recurse in the transverse axes. Apply the rank subdivision of section 7 above on each unprotected portion. The number of remaining straight readings and individual bonds is polynomial in $y$, and **no** selected bond enters them. The number of paths in any one child is bounded by the initial fixed list size.
* The averaged main test is the original bounded function composed with the assembled products, integrated in the indicated independent Haar variables, restoring each class simultaneously. It is Borel by integration of sections, has at most the original norm, and depends only on the remaining straight readings and $A$. It does not depend on the locations of the physical summands, new excluded windows or the auxiliary selections made to prove (3). These only affect the error estimate. If the original test was invariant on $A$ and the corresponding output alone, that property survives integration.
* To estimate the error, use the expansion at fixed sites of [Rays on a graph section 4](../overlap_breaking_rays_graph_dec28.md#4-the-signed-comparison), with the same truncation of the force and chain tails, first-step windows and fixed power cost in $M=a_0/a$. Each change of one portion acts on a test of its whole tuple and of the complement in (3). This holds also after fixing previously introduced Haar variables, since the different portions have disjoint bond sets. The number of terms, norms and reverse powers needed there fit a fixed $M^C$ as before. Increase $P$ in (3) to pay this cost and the polynomial telescope. Restore the tails for the averaged and original tests with the original absolute estimate.

Now recombine the signed rows and apply respectively [Frame (1)](../overlap_breaking_multiple_sites_dec28.md) and [Columns (1)](../overlap_breaking_multiple_columns_dec28.md) to the straight readings, exactly with their stated hypotheses. The same argument works on the domain of [Networks (1)](../overlap_measured_networks_dec27.md), with its invariant output test. The conclusion concerns readings of **products**, not the disclosure of all individual links of a growing path. An arbitrary such disclosure would include the selections used to prove (3).
