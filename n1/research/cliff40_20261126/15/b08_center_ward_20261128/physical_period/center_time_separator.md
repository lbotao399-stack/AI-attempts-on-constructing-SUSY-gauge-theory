# Exact center sums for two separated thermal arcs

Issue 149, Wilson–Majorana B08.3, input e8a8432. Li Botao, human operator. OpenAI Codex, calculation. At a fixed adjoint field, the two clover factors in each original Ward row can be integrated on separate arcs of the time circle. The two spatial boundary slices carry exactly $4N_s^3-1$ independent signs for the complete algebra of plaquette observables on the closed arcs, where $N_s$ is the spatial period. The common boundary data include three relative spatial winding signs. Omitting any of the three loses conditional independence.

## Conditional center law

Choose any fundamental lifts of the adjoint links and write $z_e=\pm1$ for the multiplier on link $e$. For a fine plaquette $p$, let $q_p$ be half the fundamental trace of the chosen lift around it. The lift signs have uniform counting prior. The original Wilson factor depending on them is
$$
 \prod_{p\ {\rm fine\ plaquettes}}
 \exp\!\left(\beta q_p\prod_{e\in\partial p}z_e\right).
$$
This gives a strictly positive finite measure at every finite real stiffness $\beta$. All entries of the Wilson gluino matrix depend only on the adjoint field. After extracting the two clover factors even the complementary Grassmann minor is independent of the signs. Thus one can first do the positive center sum for each term and then integrate its signed adjoint coefficient. This operation also applies at zeros of the vacuum Pfaffian. [Original center expansion](two_mass_ward_response.md#preserving-the-original-adjoint-field-and-short-slab-marginals)

Cut the time circle at two distinct slices, placing the complete four-leaf supports at source and sink in the respective closed arcs. The same choice can include both centered neighbors at the physical separation $N/3$ for $N\ge36$. Assign the spatial action on each cut slice to its outgoing arc. All other plaquette factors belong to a single arc. Given all spatial link signs on the two cuts, the interior sign sets on the complementary arcs are disjoint. Their conditional laws therefore multiply. The adjoint coefficient may depend on the entire lattice throughout this operation.

For a spatial sign configuration on a cut, retain all spatial plaquette boundary products and the three holonomies (products along fixed based coordinate cycles). Two configurations with the same plaquette products differ by a flat sign field. If its three based holonomies are $+1$, transport from a base site is path independent: fill elementary squares on the universal cover and use the three trivial periods to descend. The difference is then a site-center gauge transformation. Conversely every site-center transformation preserves all these data. With $V=N_s^3$ spatial sites, the $3V$ spatial link signs contain $V-1$ independent gauge transformations and three flat winding signs, so their plaquette array contains $3V-(V-1)-3=2V-2$ independent signs.

A change of site signs chosen independently on the two boundary slices extends to either arc and is a bijection of the summed interior signs. Multiplying both cuts by the same spatial flat sign field extends by the same field on every interior time slice, with temporal multipliers equal to one. It leaves every plaquette product fixed. For observables invariant under these changes, each conditional arc mean therefore depends only on

* the two spatial plaquette arrays, and
* for each spatial axis, the product of the two based holonomies on that axis.

These data classify the boundary pairs up to the stated transformations. Indeed use a common flat twist to match the first three holonomies. The relative signs then match the second three, and the two residual differences are independent site gauges. Relabeling the initial fundamental lifts permutes the sign configurations and the labels of this partition without changing the physical sum.

Since both conditional means already factor through these data, averaging the product given only these data gives the product of their conditional means. This is exact for each pair of elementary plaquette factors of the original clovers, for arbitrary products of plaquette observables on each arc, and for coefficients depending on any adjoint links. The final boundary law in this average is the one induced by **both** arc partition functions. The two independent histories of a Ward product each get their own boundary sum.

**Minimality.** Each closed arc can read all the spatial face signs on both boundary slices. The product of the temporal face signs in the cylinder swept out by a based spatial cycle along either arc is its relative winding sign: all interior spatial edges and all temporal edges occur twice. Thus both closed arcs can read every one of the $2(2V-2)+3=4V-1$ binary data. Every allowed boundary pair has positive Wilson weight. If a coarsening of these data preserved conditional independence for the entire invariant arc algebra, take any shared indicator as the observable on each arc. Its conditional mean must equal its square, hence is zero or one. Every original boundary label is then measurable in the coarsening. Minimality is for the complete invariant algebra. A particular clover spin row can require fewer labels.

## Eight transfer sectors

For a single time step, let $K_t(s,s')$ sum over its temporal link signs at fixed incoming and outgoing spatial signs $s,s'$. Include the incoming spatial action once. Insert a marked plaquette factor on that layer when required. Summing site signs shows that $K_t$ only uses the spatial plaquette arrays $b,b'$ and the relative triple of cycle bits $h\in\{0,1\}^3$. Here bit one denotes negative sign, so relative triples add modulo two. The same description holds for any single-layer insertion invariant under the two gauge transformations and the common flat twist.

For a periodic time circle of $N$ slices, there are eight possible initial winding triples. Their increments obey $\sum_t h_t=0$ modulo two. The exact indicator is
$$
 {\bf1}_{\{\sum_t h_t=0\}}=\frac18
 \sum_{\substack{r\in\{0,1\}^3\\\mathrm{characters}}}
       \prod_{t\ {\rm time\ slices}}(-1)^{r\cdot h_t}.
$$
The sum over the initial winding cancels $1/8$. Consequently the raw center sum with unnormalized counting measure is
$$
 2^{(V-1)N}
 \sum_{\substack{r\in\{0,1\}^3\\\mathrm{characters}}}
 \operatorname{Tr}\prod_{t\ {\rm chronological\ layers}}\!
 \left[
   \sum_{\substack{h\in\{0,1\}^3\\\mathrm{relative\ windings}}}
         (-1)^{r\cdot h}K_t(b,b';h)
 \right]_{b,b'} .
$$
The matrices have $2^{2V-2}$ rows, one for each realizable spatial plaquette array. Each slice contributes $2^{V-1}$ choices within its site-gauge orbit. Divide the raw sum by $2^{4VN}$ for the original product of normalized sign priors, retaining the original Wilson constants outside this sum. The character expansion is valid for signed marked matrices. The resulting spatial matrices can still be exponentially large.

## October observations

A bounded gauge-invariant terminal mark supported on a contractible ancestral box lying inside one arc has a fine conditional mean invariant under the transformations above. A flat center twist restricted to that box is a site gauge; extend these site signs over the fine lattice before applying gauge covariance. For two terminal marks, require their ancestral site-tag, bond-tag and output-noise sets to be disjoint at every stage, with fine supports in the respective arcs. Integrate unused outgoing links and tags by the published normalizations. At each layer the two remaining conditional sums and noise integrals then factor at fixed input. Iterating gives two fine arc likelihoods satisfying the same center factorization. This includes two well-separated contractible terminal plaquettes on compatible histories with their pullbacks inside the chosen arcs. [Published patch support, tag sharing and noise calculation](../reviews/october_local_plaquette.md) · [Actual two-slab push](two_endpoint_slabs.md)

For a spatially winding fundamental loop, the common flat twist can reverse the sign of its trace. In that case fix the individual winding triples on the cuts, or retain their characters explicitly. An observation with intersecting tag ancestry requires the shared tags in its joint likelihood.

The [integer replay](check_center_time_separator.py) uses a four-time torus with spatial sides $(2,1,1)$ and noncommuting quaternion lifts. At $\beta=(\log2)/2$ every *relative* plaquette weight is integral after removing its fixed positive factor. It compares all 32,768 raw vacuum and marked transfer entries against their reduced labels, all sixteen time-mark patterns against the eight-character expansion, and tests the strict two-valued ambiguity after dropping each relative winding. The unrestricted signed adjoint integral and its physical Ward signs remain open.

## The eight electric-flux probabilities in the original thermal trace

After the full adjoint integration the vacuum characters have an additional positivity property. Use the original thermal spin structure with antiperiodic time, finite positive Wilson stiffness and $|m|\le1/2592$. For $h\in\{0,1\}^3$, let $U_h$ multiply a spatial link slice by a fixed flat center representative of $h$. This is a commuting family of unitary involutions on the physical Hilbert space. It acts trivially on the adjoint Fock coordinates. Both the spatial plaquette weight and the one-Majorana onsite operator are invariant. Centrality makes the spatial-link convolution commute with $U_h$. Hence the original thermal transfer $T$ commutes with the orthogonal projections
$$
 \Pi_r=\frac18\sum_{h\ \mathrm{spatial\ windings}}(-1)^{r\cdot h}U_h .
$$
Placing $U_h$ at the final temporal seam changes the signs of just the temporal plaquettes that cross that seam and a selected spatial coordinate seam. The adjoint operator, its spin structure and its orientation are unchanged. This is the [published twist insertion](../reviews/twisted_sectors.md#the-temporal-part-of-a-plaquette-twist-is-a-unitary-insertion) with the original periodic spatial spin closure. At fixed adjoint field this twist shifts the required total increment by $h$ in the character formula above. Its Fourier coefficient is therefore the very same sector sum, including the common vacuum normalization. [Original thermal source transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

Write $Z_r=\operatorname{Tr}_{\rm phys}(\Pi_r T^N)$ in the common transfer normalization, and $Z=\sum_r Z_r$. Every $Z_r$ is strictly positive. In fact the Wilson convolution is injective for $\beta>0$: the power series for $\exp[(\beta/2)\operatorname{tr}_{\bf2}U]$ has nonnegative character coefficients at every order and contains spin $j$ with positive coefficient already at order $2j$. Peter–Weyl then gives a strictly positive eigenvalue on each one-link representation and hence injectivity of the finite tensor product. The onsite and Wilson multipliers are invertible at finite volume since $m>-1$, so $T$ is positive and injective on the physical space. For each $r$ the product of fundamental traces around the based spatial cycles selected by its nonzero bits, times the color-singlet empty Fock vector, is physical and has character $r$. Its continuous wave function is nonzero near the identity configuration. The positive quadratic form of $T^N$ on this nonzero vector gives $Z_r>0$. [One-Majorana transfer, (9)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md)

For $m>0$ within this cap the untwisted original fine Pfaffian is positive on every field by $\operatorname{Re}D_m\ge mI$ and continuation from large mass. Each twisted gauge partition $\operatorname{Tr}(U_hT^N)$ is therefore the integral of a strictly positive Wilson factor against this same positive sea. Its ratio to $Z$ is at least $e^{-2\beta |h|N_s^2}$, where $|h|$ counts selected spatial seams, because there are $|h|N_s^2$ changed plaquettes, each with half-trace at most one. In particular the probabilities of the eight electric fluxes satisfy
$$
 \frac{Z_{\bf0}}Z>\frac18,\qquad
 \frac{Z_{\bf0}-Z_r}Z
 =\frac14\sum_{\substack{h\ \mathrm{spatial\ windings}\\r\cdot h=1}}
 \frac{\operatorname{Tr}(U_h T^N)}Z
 >\frac14 e^{-2\beta N_s^2}\quad(r\ne0).
$$
The last bound retains one winding of weight one and uses positivity of the other three terms. Each elementary clover and the original adjoint sources are neutral under a spatial flat center twist. Thus at separated physical times the two states of any original current transition have the same $r$. Each independent Ward history sums over its own $r$ with weights $Z_r/Z$. Positivity of these weights leaves the signs of the sector Ward combinations to be determined.

The fully integrated positivity is essential. In the finite replay, take spatial fundamental lift $i$ on the first spatial seam, temporal lift $j$ on the last temporal seam, and identity elsewhere, with $ij=-ji$. All adjoint plaquettes are flat; precisely their intersecting fundamental face has holonomy $-1$. Relative to the untwisted identity lift, sector $r$ acquires the sign $(-1)^{r_1}$ after the center sum. The four odd sectors are strictly negative in the integer replay, for example $-376588489068544$ for $r=(1,0,0)$ before restoring the common positive factor. The factor is independent of $r$. This checks why individual adjoint samples cannot be normalized as eight electric-flux probabilities. [Exact finite computation](check_center_time_separator.py) · [Independent boundary-data review](../reviews/center_time_separator_scope.md)

## Strict electric-flux gap at finite spatial volume

The character estimate can be applied separately on every time layer. Fix the adjoint field, two spatial plaquette arrays, spatial representatives for them, and all temporal signs on that layer. Obtain the eight choices of the outgoing spatial winding by multiplying its links crossing the respective coordinate seams by $(-1)^{h_i}$. The only affected temporal plaquettes are in three disjoint stacks of $N_s^2$ faces. For these fixed data the winding weight is a positive constant times
$$
 \exp\!\left[\sum_{i\ {\rm spatial\ axes}}J_i(-1)^{h_i}\right],
 \qquad |J_i|\le\beta N_s^2 ,
$$
where $J_i$ is the signed sum of the original Wilson couplings on the $i$th stack. The outgoing spatial plaquettes are unchanged. Fourier summation over each bit separately multiplies the zero-character result by $\tanh J_i$ for each selected bit of $r$. Absolute values and summation over the temporal signs give an entrywise estimate for the vacuum matrices in the preceding trace:
$$
 |K_t^r(b,b')|\le [\tanh(\beta N_s^2)]^{|r|}K_t^{\bf0}(b,b').
$$
Here $|r|$ is the number of charged spatial directions. Multiply all $n$ chronological layer entries on a closed path, then sum the paths. A positive fieldwise vacuum Pfaffian can be integrated through this inequality; $m=0$ follows by continuity from positive mass at fixed lattice sizes. In pure Wilson theory the vacuum coefficient is one. Thus for the original positive-mass or zero-mass Wilson–Majorana vacuum and for the pure Wilson vacuum, at each fixed spatial size and every thermal length for which the trace is defined,
$$
 0<\frac{Z_r(n)}{Z_{\bf0}(n)}
   \le [\tanh(\beta N_s^2)]^{n|r|},\qquad
 \frac{Z_{\bf0}(n)}{Z(n)}
   \ge [1+\tanh^n(\beta N_s^2)]^{-3}.
$$
The preceding transfer positivity proves strict positivity of each sector at $m=0$ as well. Taking $n$th roots and then $n\to\infty$ at fixed spatial size gives an actual spectral gap. If $\Lambda_r$ is the largest eigenvalue of the physical transfer in sector $r$, compactness and positivity give
$$
 \log\frac{\Lambda_{\bf0}}{\Lambda_r}
   \ge |r|\log\coth(\beta N_s^2)>0\qquad(r\ne{\bf0}).
$$
In particular **every** ground state has trivial electric flux. The lower bound decreases to zero as $\beta N_s^2$ grows. The integrated flux-sector coefficients are unchanged upon integrating the complete October output against its normalized kernel. The [Lean replay](../OctoberCenterSectors.lean) checks the eight winding characters’ orthogonality, the product bound on a sum of closed paths, and commutation of their linear projection with the actual October push, even at a specified outgoing configuration. [Build receipts](../center_sectors_receipt.json)

For the original positive-mass clover, the normalized positive spin Gram in the zero-flux sector is bounded above by $[1+\tanh^n(\beta N_s^2)]^3$ times the unrestricted Gram as a quadratic form, since every neutral transition lies in one sector. This transfers upper bounds on the complete current to that specified sector. Wherever a physical even–odd gap has separately been proved and the largest physical eigenvalue is even, all its eigenvectors belong to even zero flux. Hence the odd gap restricted to the same electric flux is at least the unrestricted odd gap. The [independent electric-flux review](../reviews/electric_flux_gap_scope.md) also bounds the largest odd eigenvalue in each nontrivial flux sector using the same-field fermionic seam estimate.
