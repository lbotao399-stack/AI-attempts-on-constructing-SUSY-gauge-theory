# Coincident products from the compact Higgs sequence

A Wick rule at one point does not define products of several labels on collision diagonals. Here we construct one **local extension scheme** on the actual sequence of [Higgs fields](higgs_fields.md), including the sector and drift choices of [Selection](higgs_selection.md). All fixed numbers and degrees of the stated labels are allowed. In particular an ordered word can have overlapping support at every slot. The scheme preserves the elementary equation contacts, the full separated hierarchy and the rigid supersymmetry Ward identity. A derivative on a single label inside an extended product can introduce an additional local contact. The convention on that issue is specified in the Ward calculation.

The method is a lattice version of recursive extension of distributions from separated clusters. We give the proof. We need no assumption of an interacting multiscale bound for this zero-coupling trajectory. This result does not extend the [interacting local-column estimates](local_ward.md) to the same class.

## 1. Domain and prescription

Use the limiting columns $q,F,X^\pm,D,\chi,\xi$ and their local derivatives from [Fields (1)–(4)](higgs_fields.md#1-trajectory-and-physical-source-fields). The constant $q$ is the canonical scalar mean times $g$, as in that note. It is an external variable in a conditional contraction. Include finite jets of $F,X,D$ with engineering dimension two before derivatives, and of the principal and algebraic fermions with dimension $3/2$. Derivatives increase the dimension by one. Fixed lattice offsets, averages and fixed covariant derivative stencils are allowed. Include the free first-limit polar derivative $2D_{\rm ov}/a$ as a spin derivative and the range-two filter as a multiplier of order zero. An allowed field slot is a finite linear combination of these entries with polynomial coefficients in $q,\bar q$, or smooth covariant coefficients with polynomial bounds, evaluated at the label root. Use a common upper dimension for sums, with integer derivative increments in a given statistics. Record it as part of the label. For example count a term $q\Psi$ as dimension $5/2$ when added to a differentiated spinor, even if its infrared behavior is better. In this convention scalar background coefficients may raise the assigned dimension. Each elementary leg of a fixed label has its own assignment.

At a site take an ordered tensor of finitely many slots, transported to that site. Call this a vertex. Wick-order within a vertex by the finite conditional nonzero-momentum rule in [Fields section 4](higgs_fields.md#4-smearing-wick-labels-and-the-other-phases), using the actual $q_x$ in the formula for the subtraction. Fields in different vertices are kept distinct even when the sites are equal. Pair contractions of Grassmann slots carry their exterior sign. Use invariant tensors and the same external path domain as in Fields. Each product with vertices $1,\ldots,v$ has a joint smooth compact test $f(x_1,\ldots,x_v)$ in physical space, evaluated with $a^{4v}$ counting measure. We first prove the construction for a finite list of specified slots and stencils. It is compatible with taking longer lists, and one diagonal selection works with the fixed generating stencils, polynomial tensor operations and contractions below. Arbitrary smooth background-dependent multipliers can also be taken in a previously fixed countable list. No uniformity over an unbounded family of varying functions is assumed.

For the deterministic reference contractions use the first-limit symbols at a common $q$, with the periodic zero dropped, AP signs on spinors, and all indicated linear stencils. The momenta include the physical $a$ as in Fields. Each contraction is a kernel $K_{e,a}(x_i-x_j;q)$ with its actual indices, orientations and slot orders. Indices and $q$ are suppressed in the proof. In the first-limit probability law:

* above threshold, the dropped zero modes contribute additional independent Gaussian constants in the retained slots;
* at and below threshold, the extra constants have the laws of [Limits](sqcd_limits.md), possibly non-Gaussian.

Both types have moments bounded by $C_j L_a^{-2j}$ at order $j$ for an undifferentiated $F,X,D$ and vanish after an ordinary derivative. They are included at the end. A color tensor or coefficient depending on $q$ is left uncontracted. It is shared by **all** parts of the word, including its counterterms.

We describe the numerical extension on a pairing graph before explaining how to implement it on the original non-Gaussian integral. A vertex has a position even if there is no edge on it. There are no loops from a vertex to itself, by the Wick rule. There may be several edges between distinct vertices. For an edge $e$ let $w_e$ be the sum of its leg dimensions, an integer at least three. For a connected graph $G$ put
$$
        W_G=\sum_{e\in G}w_e,\qquad
        D_G=4(|V_G|-1),\qquad \omega_G=W_G-D_G .
$$
The same expressions can be used for a disconnected graph when all vertices must lie in one ball. Fix an ordering to keep the sign of the complete contraction, then use the following construction on its scalar components. It is multilinear in the edge kernels.

**Theorem.** There are counterterms supported on clusters of diameter at most $C_G a$ which give a finite distributional limit of all the products just specified. They are functions of the lattice fields and a deterministic list of coefficients computable from the conditional Gaussian kernels. They require no division by a field-dependent vacuum coefficient of the interacting finite theory. For separated labels only the original one-vertex Wick subtractions remain. If a pairing graph is a forest, including a single spin equation contact, it receives **no** further subtraction. The limit is made from continuum kernels by the same recursion, with a fixed physical Taylor cutoff. It has Euclidean covariance for the limiting tensors and graded permutation symmetry with the choices in section 3. Every result uses the same normalization as the empty lattice integral.

## 2. The two kernel estimates

Let $\Delta_a$ be any physical nearest-neighbor difference with its $a^{-1}$, using columns on a lifted chart. Work in a fixed bounded testing region with the spin seams outside a larger region. For every fixed $j$ there are constants polynomially bounded in $\|q\|$, independent of $a$ and large $L_a$, such that
$$
  |\Delta_a^j K_{e,a}(x;q)|\le C_j(q)(|x|+a)^{-w_e-j}.                 \tag{1}
$$
For tests $\varphi$ supported in a ball of radius $r$, $a\le r\le1$, and for some finite $k$,
$$
 \begin{aligned}
     \left|a^4\sum_x K_{e,a}(x;q)\varphi(x)\right|
         &\le C(q)\,r^{4-w_e}\|\varphi\|_{k,r},\\
     \|\varphi\|_{k,r}&=\max_{0\le j\le k} r^j\|\Delta_a^j\varphi\|_\infty .
 \end{aligned}                                                          \tag{2}
$$
In the norm take all coordinate choices and use zero outside the compact test chart. Apply the analogous definitions to any fixed number of test variables. For fixed tests the kernels converge as distributions, and off the origin with any fixed differences, to the continuum contractions of Fields. Convergence also holds along $q_a\to q$ on the cone, including approach to zero, and for tests whose sampled differences converge uniformly through all fixed orders on a common compact set.

To verify this, each Fourier symbol before the $L_a^{-4}$ sum weight has the near-zero integrable estimate of [Fields (7)](higgs_fields.md#3-derivation-from-the-finite-gaussian-on-the-regular-cone) and the corresponding bosonic one. More explicitly on dyadic physical frequencies $R\ge1$ derivatives of order $l$ are bounded by $C_l(q) R^{w_e-4-l}$, including the top region $R\asymp a^{-1}$ treated as a periodic symbol. Below one use a constant for bosons or $C(q)/|p|$ for spin before insertions of difference factors. Derivatives of the free overlap itself have the asserted one-derivative estimate because it is smooth on the zone and vanishes linearly at zero. A centered grid integral of $|p|^{-1}$ on the AP grid is bounded uniformly at low frequencies. The periodic zero is omitted. For (2) use discrete summation by parts to bound the sampled Fourier transform of the test by
$C r^4(1+r|p|)^{-k}\|\varphi\|_{k,r}$. Taking $k>w_e+4$ and summing these bounds gives (2). This argument applies to contacts, even if the absolute position kernel would give an extra logarithm.

For (1) use smooth dyadic annuli in physical momentum and integrate by parts, giving the infinite-grid-reference bound $C_j(q)R^{w_e+j}(1+R|x|)^{-k}$ on a shell $R\ge1$ with any fixed $k$. Its nontrivial periodic images in a fixed bounded chart are summably bounded by the same integration by parts at $x+L_a m$ for $m\ne0$, with the appropriate phases. At lower frequencies use the preceding integrable bound directly. Sum the geometric series with $k>w_e+j+4$, stopping at the inverse spacing. Fixed offsets obey the same estimate with changed constants, also at $|x|\le C a$. This proves (1). Fixed-frequency convergence and these bounds prove the indicated off-origin and test convergence. For a sequence of varying discrete tests, summation by parts gives the same summable tail, and at bounded frequencies the finite sums converge uniformly on compact frequency sets by the Riemann rule. The argument uses the unshifted root-frame symbols **after** the first limit only.

## 3. Local numerical recursion

For a graph $G$ use one root and the relative variables $y=(x_i-x_{\rm root})_{i\ne\rm root}$. Kernels and counterterms act on these with $a^{D_G}$ times counting measure. When evaluating a subgraph $G[A]$ induced by a vertex set $A$, keep its root position fixed while varying the other positions in $A$. For smooth test $f$ use the lattice Taylor operation
$$
 \begin{aligned}
  T_{G,a} f(y)
    &=\chi_G(y)\sum_{|\alpha|\le\omega_G}
                   P_{\alpha,a}(y)\,(\Delta_a^+)^\alpha f(0),\\
  P_{\alpha,a}(y)&=\prod_j\frac1{\alpha_j!}
                       \prod_{l=0}^{\alpha_j-1}(y_j-l a).
 \end{aligned}                                                          \tag{3}
$$
Here $\Delta^+_a$ is the forward divided difference. Use a smooth compact cutoff equal to one near the origin, depending on the sum of squares of all pair distances in the cluster. Its unit is a fixed physical reference length. The product polynomial times a jet has the displayed value on all positive and negative indices. For example $\Delta_a^+(y(y-a)/2)=y$. In particular the pure polynomial without the cutoff matches all the indicated forward jets at zero for sufficiently small $a$. The continuum operation uses the ordinary Taylor polynomial with this cutoff.

Define the prepared graph $\bar R_{G,a}$ by the following **finite** sum:
$$
  \bar R_{G,a}
    =\sum_{\mathcal D}
       \left(\prod_{A\in\mathcal D} C_{G[A],a}\right)
       \left(\prod_{e\notin\bigcup_{A\in\mathcal D}E(G[A])}K_{e,a}\right).
                                                                        \tag{4}
$$
Sum over families of pairwise disjoint proper subsets with at least two vertices each, including the empty family. A zero counterterm makes its summand zero. Products at this stage can be taken as ordinary lattice functions using normalized delta densities. Define
$$
  C_{G,a}(f)=
   \begin{cases}
     -\bar R_{G,a}(T_{G,a} f),&
       G\ \text{connected},\ |V_G|\ge2,\ \omega_G\ge0,\
                   \text{all vertex degrees at least two},\\
     0,&\text{otherwise},
   \end{cases}
              \qquad R_{G,a}=\bar R_{G,a}+C_{G,a}.                      \tag{5}
$$
A nonzero counterterm is a linear combination of forward jets of $f$ at zero. Equivalently it is supported on a fixed finite set of shifted diagonals of diameter $O_G(a)$, with coefficients $-\bar R_{G,a}(\chi_G P_{\alpha,a})$. Products in (4) on a lattice apply the shifts to the entire residual test **including crossing kernels**. Replacing them by jets on the external test alone before forming that product can give a different contact. Disjoint sets cannot have an ordering ambiguity. Contributions from nested sets are already contained in the smaller $C$'s. The empty graph on one vertex acts as identity in its position.

Average each new $C$ over the choice of root, permuting positions and assigning its translated delta distribution relative to that root, **before** using it on larger graphs. This is an average of full translation-invariant counterterms, since any chosen root can be the variable integrated over the entire diagonal. Equivalently in rooted variables average (3) pulled back by the integral changes of relative coordinates. One may also average over signed lattice-axis choices in (3). Use identical rules on graphs related by relabeling. They give the same continuum Taylor formula under Euclidean rotations, since the jet truncation is by total degree and the cutoff is radial in the stated pair distances. All exponential, factorial or orientation factors of an original label stay in its tensor. There are no extra graph multiplicities for labeled slots.


## 4. Induction, including proper subcollisions

We prove convergence and the following bound for relative-coordinate tests supported at diameter at most $r$, $a\le r\le1$:
$$
        |R_{G,a}(f)|\le C_G(q)\,
              r^{-\omega_G}(1+|\log r|)^{b_G}\|f\|_{k_G,r}.              \tag{6}
$$
All exponents are finite at each graph. Constants can depend on a fixed enlargement of the test region. Fixed comparability changes of the radii and roots do not change the bound. We prove simultaneously that the jet coefficients in (5) are bounded by
$$
       C_G(q)\,a^{|\alpha|-\omega_G}
                                    (1+|\log a|)^{b_G}.                 \tag{7}
$$
A δ density here is normalized with the actual lattice measure. Hence (7) bounds the **value** of a counterterm as a lattice function by $C_G(q)a^{-W_G}(1+|\log a|)^{b_G}$, because the jet of order $j$ costs $a^{-D_G-j}$. All constants can be taken polynomial in $\|q\|$. We use the continuum convergence on fixed tests also for discrete tests converging with all fixed differences on a common compact support. The proof of this stronger version is the same induction, as detailed below.

**Independent factors.** For a disconnected graph (4)–(5) factor as the tensor product of $R$ for all components. No counterterm joining them is allowed. Besides component-relative variables there are four free coordinates per extra component. Their integration costs $O(r^4)$ each, giving (6) with the indicated $D_G$. If there is a vertex of degree one, no counterterm can include it. Remove its unique edge and that vertex, and use its position relative to the neighbor as an independent coordinate. The result is the tensor product of the single kernel with the smaller graph in these coordinates. The estimate (2) proves (6), even if that single kernel is a derivative of a delta distribution. This proves the forest assertion. Tensor bounds on a joint test follow by applying one estimate while holding the other variables fixed, moving their differences onto the test, and using the other estimate. The changes of coordinates are integral and unimodular with a bounded number of unit steps per transformed difference.

The corresponding convergence of tensor products uses the same bounds. For example applying the first kernel to a test depending on the other variables also gives convergence of every fixed difference in the latter variables to the differentiated smooth result. For uniform convergence on a compact parameter range take a subsequence of parameter positions tending to any limit and apply the varying-test assertion on the first variable. This proves the claim by compactness. The argument is applicable to the induction hypothesis as well as (2).

**A shell away from the entire diagonal.** For a graph still to be treated suppose the support lies at diameter between $r/2$ and $2r$. For $r>C_G a$ a smooth partition on this shell separates the vertices into two nonempty clusters $A,B$ such that **all** cross distances are at least $c_G r$ on the indicated patch. Indeed a graph joining pairs within a sufficiently small fraction of the diameter cannot be connected. On the compact rescaled shell take a finite smooth partition with a smaller positive separation. Its differences of order $j$ cost $C_j r^{-j}$. By locality no counterterm in (4) can meet both clusters on that patch. Consequently there is the exact equality there
$$
              \bar R_{G,a}
                  = R_{G[A],a}\ R_{G[B],a}\prod_{e\ {\rm cross}}K_{e,a}.
                                                                        \tag{8}
$$
Every subgraph in (8) is induced. In particular all proper coincidences are already covered on this shell. Apply the tensor estimates to the test multiplied by the smooth cross kernels. Their differences use (1) with a fixed reduction of separation, enlarging $C_G$ enough to allow all the needed steps on the partitioned support. One free relative cluster position contributes $O(r^4)$. This gives the right side of (6) for $\bar R_{G,a}$ on this shell. If $a\le r\le C_G a$, the pointwise bound on every smaller counterterm from (7) and (1) bounds the entire sum (4) by $C_G(q)a^{-W_G}$ times powers of $1+|\log a|$. Integration on this innermost region gives the same bound with $r$ comparable to $a$, including at the exact diagonal.

For each fixed separated shell, (8) also proves convergence by induction on the smaller tensor factors, using off-origin convergence of all fixed differences of the cross kernels. This defines the continuum prepared distribution off the entire diagonal consistently, since it is the limit there of the same finite sum. It avoids any undefined multiplication of continuum distributions through a subcollision.

**Extension to the origin.** If $\omega_G<0$ the shell bounds form a summable geometric series to zero, including the innermost region. Otherwise on a shell of radius $t\ge a$ the scaled seminorm of $\chi_G P_{\alpha,a}$ is at most $C t^{|\alpha|}$ on its compact support, up to fixed cutoff constants. Sum the prepared bound dyadically from $a$ to a fixed physical radius. This proves (7), allowing one extra power of $1+|\log a|$ at equality.

For (6) apply $\bar R_{G,a}$ to $f-T_{G,a} f$. At $t\le r$ inside the region where the cutoff is one,
$$
       \|f-T_{G,a} f\|_{\text{shell},k,t}
          \le C (t/r)^{\omega_G+1}
                          \|f\|_{k+\omega_G+1,r}.                       \tag{9}
$$
Here the left side includes a smooth shell partition, and the innermost ball uses $t$ comparable to $a$. To prove the discrete version, first omit the cutoff. All forward jets of the difference through degree $\omega_G$ vanish at zero. Move to a point of the shell by signed unit lattice steps. Telescoping the order-$\omega_G$ differences costs $Ct$ times the sup norm of the next difference since a backward step uses a shifted forward one. Repeat through lower orders, obtaining the powers of $t$ for the required seminorm. For higher derivatives the polynomial vanishes and $t\le r$ suffices. The discrete product rule with the shell partition gives (9), with only fixed shifts and enlargements of the region. Where the fixed cutoff changes the bound follows with a larger constant. Averaging choices of root uses these same estimates in the corresponding linear coordinates.

For $t\ge r$, the part from the polynomial has scaled norm at most $C\sum_{j\le\omega_G}(t/r)^j\|f\|_{k+\omega_G,r}$. Sum the shell bounds on both ranges. In the inner range the extra power in (9) makes the sum convergent. The outer range costs at most $r^{-\omega_G}$ times fixed powers of $1+|\log r|$. This establishes (6). For a fixed physical test the same estimate (9) makes the omitted shells $t<\delta$ uniformly negligible as $\delta\downarrow0$. On the retained shells the jets converge to ordinary Taylor jets, and (8) gives convergence. These statements hold with exactly the same proof for the varying tests specified above. This completes the induction.

An immediate consequence is that the limit depends on the continuum kernel entries, the assigned dimensions and the declared Taylor operation. It is independent of how the lattice approached those kernels under (1)–(2) and the stated convergence. In particular a sum of kernels with a common assignment whose continuum distribution and separated limit vanish contributes zero on that edge. For a difference of several readings use the multilinearity at each fixed graph, with the same extension prescription for the compared terms. No statement is made about their **unsubtracted** difference on a collision diagonal.

## 5. Implementation without access to the limiting random scalar

We describe a finite insertion rule, since just integrating the numerical $R$ against a putative continuum probability would not be a lattice construction. All reference kernels and counterterms in (3)–(5) at finite $a,N$ can be computed deterministically at any scalar input using the off-cone continuation in Fields section 4. In those coefficients use zero-momentum omission and the physical shifts of the stencils, and compute in an ordinary parallel reference frame. For fixed $N$ they are smooth with at most polynomial growth in their scalar input, as are their fixed derivatives. This follows from the one-edge formulas there, finite sums, and the shift support of (3). The physical cutoff in (3) fits within a lifted chart for all large $N$. One can enlarge the starting $N$ for any fixed list.

For each product of vertices use the sum of the following insertions under the **original measure**.

1. Include the product with each vertex Wick-ordered individually as in section 1.
2. Take any nonempty family of disjoint vertex sets, now allowing the full set. In each set $A$ choose any internal partial matching of original legs at different vertices, with graph $H$ on all of $A$ eligible for (5). Use $C_{H,a}$ as a lattice density on the positions in $A$. Take the coefficients in it at $q_x=g\phi_x/a$ at a root of that cluster. Use the declared root average if needed. Delete the contracted legs. Multiply by the sign of this ordered matching, leaving the remaining slots in their original order.
3. For each such cluster Wick-order **jointly** all of its remaining slots, across the vertices in the cluster as well as within a vertex. Use the same root reference at the actual shifted offsets of these slots. Keep ordinary single-vertex Wick order on all vertices outside the clusters. Integrate the whole insertion with the original test and measure. Sum over the matchings and disjoint families.

A cluster can use one site as a common color frame with transports within the bounded lattice offsets of its support. Transform the open indices at their original anchors and keep all external tensor contractions. The subtractions in a cluster are equivariant because $q_x$ and every kernel and $C$ in that reference transform by the same constant color rotation. The weights for the shifted diagonals include the appropriate inverse powers of $a$ from (3). They are local at a bounded number of lattice steps depending on the fixed label list, even though the *numerical* coefficients use finite sums of reference propagators over a physical ball. The original stencils, such as an overlap derivative, retain their original range. At finite $N$ no reference gauge fixing of the integrated links is involved.

To verify the rule, take the first limit at this fixed $N$. Conditional on the resulting background and the extra constants of section 1, all ordinary slots split into the indicated Gaussian slots and constants. The latter are left uncontracted. The reference kernels in the subtractions equal the actual nonconstant contractions in the flat frame. Wick expansion of term 1 has no internal vertex edges. In term 2, joint Wick ordering in term 3 forbids **additional** edges inside any contracted cluster. Thus for every full pairing of the Gaussian slots, its internal edges on a selected vertex set are exactly the induced graph on that set. Conversely each disjoint family of such induced subgraphs occurs once. The two exterior signs multiply to the full permutation sign because partial contractions can be performed first. The result is exactly (4)–(5) including the total counterterm. Without joint Wick order in step 3 the induced-graph identity would fail.

By (6), all remaining graphs have polynomial envelopes in the common $q$ after smearing, uniform as $a\to0$. Any positive power of the extra constants tends to zero with these bounds. For the regular mixture integrate by [Large boxes](sqcd_volume.md). For a selected orbit use compact convergence and the uniform moments in [Selection](higgs_selection.md). For a background tending to zero use the same statement of section 2 at that point. The conditional continuum extension is the joint limit. On disjoint supports proper clusters crossing the separation are absent by locality, so the construction agrees with the original Wick prescription there.

Finally append these insertions to the finite test arrays of [Fields section 5](higgs_fields.md#5-a-single-sequence-of-actual-compact-integrals). Include their numerical coefficients and finite powers of $a^{-1}$ **inside** the fixed-box comparisons. Bound the lists, stencil degrees, and number of slots by the running $N$ with a fixed enumeration of allowed elementary types. The fixed-box comparison follows by polynomial growth and [Stability](sqcd_stability.md), regardless of how large the constants are at that $N$. In particular one may compare the whole finite numerical counterterm at each position, avoiding any need for an off-cone bound uniform in $N$. Joint smearing then costs only the previously allowed powers and finite path sums. Thus a single sequence works, with the original normalization, on every fixed product of the declared generators.


## 6. An executable finite recursion

[The reference calculator](wick_graph.py) implements (3)–(5) for small labeled matchings, preserving exact rational inputs. It takes integer offsets, a compact cutoff and the edge values in the selected lattice units. In these units the Taylor operation does not require a dense matrix inversion. If $z$ is the vector of relative integer offsets and $m$ a nonnegative multi-index with $|m|\le k=\omega_G$, the weight of the test sample at $m$ is
$$
        \prod_j {z_j\choose m_j}\,
         (-1)^{k-|m|}{\sum_j z_j-|m|-1\choose k-|m|}.
$$
Indeed in (3) the powers of $a$ cancel on expanding the forward differences. Use $\binom zl\binom lm=\binom zm\binom{z-m}{l-m}$ componentwise, then the binomial convolution and the partial alternating sum. These are polynomial identities, hence valid for negative offsets too. The cell factor in computing a jet coefficient cancels the inverse cell volume of its delta density.

[The exact checks](check_wick_graph.py) include a four-dimensional two-spin-edge subtraction, a signed delta attached to a leaf, a double-edge cluster inside a triangle, two disjoint simultaneous counterterms and the current-jet example in [the Ward prescription](wick_ward.md). The reduced one-dimensional tests check the combinatorics only. The finite plateau cutoffs in these tests are chosen to check interpolation and moment identities. In the limit proof the cutoff is smooth and fixed in **physical** units.
