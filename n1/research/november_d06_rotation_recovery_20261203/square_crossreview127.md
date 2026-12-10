# Independent audit of intersecting plane calendars and a degree-weighted Wilson tube improvement

Original Wilson–Majorana D06 Issue #300 / PR #303, R127 input 381729804aa84c558ad1c9e83e4a4eabf4c2e958, main 30547abd7e244914dc7db866fa854e93794b83bb, frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Operator Renko6626, native Dot Astra independent cross-review of the intersection supplier in square_review127.md (separate from that note's author and from square127.md author); no Codex. Inherit square127.md blob 94157b0f08f3db8b9d7fa0cfb06e62f97a51b121 for actual signed accretivity, true fixed-floor masked coefficients, CT bound, signed/Wick physical restoration and oddification. This is a condition on *Peter–Weyl coefficient loads*, not a statement about physical prevalence of planar gauge configurations or completion of D06.

**Scope verdict: PASS.** Within each coordinate orientation use one arbitrary cyclic D-separated calendar of whole spatial planes per original clock. No separation between different orientations or restriction on intersections; select the union of their **tangential** bonds, counting a shared bond's grade once. Require N≥D (cofinally automatic). The positive scalar comparison row for their vertex union is bounded by the aligned D-comb union row based at a triple intersection, without assuming D divides N. The author's radii 2.26, 2.31, 2.33, 2.34 for D=2,3,4,6 respectively pass. Below a weighted row test on the **actual valence** improves the admissible radii to 2.33, 2.41, 2.44, 2.45 at the same common b=1.001, v=1. A finite union of such admitted witness tests (including other square127 certificates) is permissible by the original finite-grade extraction argument; this is not extra suppression of the whole unfiltered V.

## 1. Independent domination at arbitrary off-center starting sites

Write k=h c(b), h=.12500001, c(w)=(w+w^-1)/2, and G=(I−kA)^-1 on the positive unsigned cubic torus, 6k<1. Its exact resolvent representation is
```
 G = ∫_0^∞ exp(−(1−6k)t) exp[k t (A−6I)] dt .
```
This identity is finite-matrix functional calculus (or integration of the semigroup derivative); it does not replace the genuine Wilson kernel with a free kernel. The second factor is precisely a product of three independent cyclic birth-death heat kernels conditional on the continuous time t. At fixed discrete jump count the coordinates would not be independent.

For one axis use the *integer-cover* kernel h_t(z) with generator k(S+S^-1−2I). A constructive proof of symmetric decrease is Euler iteration with small step a=tk/n<=1/3: for d_i=p_i−p_(i+1), i>=0, symmetric p gives d'_0=(1−3a)d_0+a d_1 and d'_i=(1−2a)d_i+a(d_(i−1)+d_(i+1)) for i>=1. Both preserve nonnegativity from the initial delta. The bounded convolution generator on ℓ¹ gives norm convergence of its Euler powers to exp(tL), hence the property holds exactly in continuous time. A nonempty cyclic D-separated calendar lifted periodically into Z stays D-separated, including wraparound. From any start use its closest lift to the left inclusive at distance a0>=0 and its closest to the strict right at b0>0. Then a0+b0>=D. On each ray subsequent lift distances grow by at least D. Compress left distances to a'=min(a0,D) plus multiples of D; compress the right to D−a' plus multiples of D. All decreased, by the separation bound. Their union is one translated D-comb; endpoint a'=0 or D counts the origin only once. Symmetric decrease now gives at most the translated comb mass. Maximization over the translation uses an ADDITIONAL fact: the period-D heat kernel is a symmetric convolution square at half time, and its value at displacement a' is an inner product of two cyclic shifts of one vector, at most its squared norm at zero by Cauchy. Merely asserting an arbitrary symmetric unimodal array peaks on a centered comb would be incorrect. The empty calendar contributes zero.

Thus for every start and time all three hit probabilities p_i lie in [0,p], p=p_D(t,0). The probability of any coordinate hit is ≤1−(1−p)^3 by independence. Integrating this with the resolvent weight proves the claimed aligned D³ union row. With D|N and all three regular calendars through the start the comparison row is exact, irrespective of the subsequent Wilson form bound.

## 2. Stronger actual tube via the literal tangential-bond valence

If H consists of the union of tangential stored bonds of these planes, the degree m(y) of its undirected adjacency is exactly 0,4,6,6 as y belongs to zero, one, two or three selected coordinate planes (or the corresponding number of incident oriented bonds with multiplicity on the cofinal torus). With one plane two axis directions occur twice each; with two distinct planes every direction occurs. A bond tangent to several planes is counted only once. Equivalently, for binary coordinate-membership indicators i,j,l, 
```
 m = 4(i+j+l)−2(ij+il+jl).
```
This formula is coordinatewise nondecreasing on {0,1}³; it does not count plane multiplicity as extra price.

The entrywise Wilson/Hermitian comparison and all deletions use A_H <= diag(m) as forms (edgewise twice the absolute product ≤ sum of endpoint squares). The additional coefficient is delta=h[c(bu)−c(b)]>=0. On the support E={m>0}, consider the symmetric nonnegative kernel B=diag(sqrt m) E*G E diag(sqrt m). For the strictly positive test vector z_i=sqrt(m_i) on E, (Bz)_i/z_i=(G m)(i). If these row ratios are <=R, then for any vector f,
```
  <f,Bf> ≤ Σ_ij B_ij (|f_i|² z_j/z_i + |f_j|² z_i/z_j)/2
          ≤ R ||f||² .
```
Equality of the two cross-term row sums uses symmetry. Squaring the factor G^(1/2) E diag(sqrt m) on its two sides gives delta E diag(m) E*<=delta R G^-1. This is valid on arbitrary irregular calendars; A_H itself need not commute with G. For no marked vertices the form trivially vanishes.

Conditional on time, the independent coordinate indicators with parameters p_i<=p satisfy E[m]<=12p−6p², by coordinatewise monotonicity (or by partial derivative 4−2(p_j+p_l)>=0). Consequently R can be taken as 12L_1(D)−6L_2(D), where
```
 L_j(D) = ∫ e^{-(1−6k)t} p_D(t,0)^j dt
        = D^-j Σ_(n_1,...,n_j mod D)
           [1−k(2(3−j)+Σ_l 2 cos(2πn_l/D))]^-1 .
```
The last formula is diagonal Fourier evaluation of j independent coordinates, the remaining ones unconstrained. For reference the older union-only row is R_U=3L_1−3L_2+L_3; using m<=6 would give 6R_U. At D=2,3,4,6 all one-dimensional adjacency eigenvalues 2cos(2πn/D) are integers, so every displayed number is rational at the explicitly rational b,h. Exact untruncated resolvent arithmetic gives the following lower coercivity margins g=(1−delta R)(1−6k):
```
 D       R (upper)      u       proven g >
 2       20.801        2.33     .00264
 3       19.201        2.41     .00191
 4       18.701        2.44     .00109
 6       18.513        2.45     .00118
```
These exceed 1/20000 and leave the same signed Combes–Thomas margin, since the perturbation is at most 6hbu(exp(10^-6)−1)<1/50000. This scalar weighted comparison and the exact coherent/source restoration, not the individual norm of a complex hop, are what permit the genuine Wilson gain. It applies uniformly to any subset of nominated bonds as a radius certificate and to arbitrary deletions of the original Green coefficients. Receipts for the original same two clocks, b-tail, finite ordered-chain lift and oddified physical H_selected(u,W)<=poly(beta)W³+sp are in square127.md, unchanged. In the stronger crossing-stack witness the additional score is sum(g_e log u) over the union of nominated tangential bonds on both distinct clocks; e.g. D=6 needs J_planes >= beta/(4 log 2.45), not three times the actual union grade. No full exponent upgrade, no scalar physical band claim, no G or score change.

**Independent checks.** verify_square_crossreview127.py uses exact rational cyclic Fourier denominators AND direct Poisson-equation inversion on reflection/permutation compressed D³ cells; checks actual H valences on irregular overlapping finite cyclic families, semigroup/Euler shifted-comb bounds with all start residues, and rational CT/coercivity margins for both sets of radii. SquareCrossReview127.lean formally checks the elementary weighted Schur edgewise inequality, expected-degree monotonicity and aligned degree algebra. These finite components are not a formalization of the full Wilson theory.
