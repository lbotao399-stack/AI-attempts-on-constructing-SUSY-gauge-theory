# Native AP spacetime smearing: linear filter cost across clock collisions

Use the original positive physical AP transfer, exact signed vacuum, Gauss projection and coherent grade/order as in [the multiclock estimate](AP_NATIVE_MULTICLOCK_FILTER.md). At each physical lattice position \(z=(t,\mathbf x)\), let \(A_{i,a}(\mathbf x)\) be one of the original gauge-singlet slice marks with uniform operator norm \(M_i\), including its prescribed translate and rotation. As one native family, the single-root magnetic clover dressings in [the native odd packet theorem](AP_NATIVE_ODD_TRANSITION_WINDOW.md) meet this hypothesis in the bare cap before any divergent field normalization: adjoint spatial transports are unitary, \(\ell^2\)-normalized packets and covariant heat persist in that norm, the clover is uniformly bounded, and the coherent local CAR bound contains only \(((1+m)I+W_{\rm sp})^{-1}\preceq(1+m)^{-1}I\). The starts and paths may vary. This is a slice formulation; widths extending over several time links require actual bounded completed representatives and vacuum-power bookkeeping separately.

Take spacetime sampling cells of side \(a\), with \(N_ta=\mathcal T\), and use compact physical time supports in \([0,L]\) and compact physical spatial support for each slot. At a fixed bounded \(\mathcal T\) use a single cut and circle distance; for expanding volumes use a chart containing the compact supports. Reflected tests may use symmetric charts across the reflection plane. Denote by \(F_a(\mathbf z)\) the original cyclically ordered normalized trace at pairwise distinct times, with its fixed grading sign in each order chamber. The common vacuum-power split gives \(|F_a|\le M=\prod_i M_i\). On coincident lattice clocks use any prescribed actual completion obeying that same norm bound, if available, or simply omit such tuples. The resulting theorem is **insensitive** to a norm-bounded completion; it does not assert positivity or correctness for an arbitrary literal Grassmann collision rule.

## Cell-integrated testing

For compact bounded spacetime tests use cell-integrated weights, e.g. \(w_{i,a}(t,\mathbf x)=\int_{\mathrm{cell}(t,\mathbf x)} f_i\). Spatial position sums can be taken *before* the clock estimate, since absolute values satisfy
\[
 \sum_{\mathbf x}|w_{i,a}(t,\mathbf x)|\le a\,U_i,\qquad
 U_i=\mathop{\rm ess\,sup}_t\int_{\mathbb R^3}|f_i(t,\mathbf x)|\,d^3x .
\]
The total time weight is at most \((L+2a)U_i\). Thus no spatial pointwise regularity or translation differentiability of the native mark is needed. A joint test is also allowed if the spatial integral of its absolute value is bounded uniformly on its compact time chart. Riemann replacement by cell averaging is bounded for continuous functions by their actual \(L^1\) modulus; more generally every \(L^1\) approximation changes any smearing by at most \(M\) times that \(L^1\) error. This last statement follows directly by viewing \(F_a\) as piecewise constant on the product cells, with no claim that the values at spatial lattice sites converge pointwise.

Let \(F_{a,\epsilon}\) take each actual mark through its Gaussian physical-energy filter of common standard deviation \(\epsilon\), as in the multiclock theorem, with the same seam and ordering on the original strictly separated words. Write \(D(\mathbf t)=\min_{i<j}\operatorname{dist}_{\mathcal T}(t_i,t_j)\), equal to the shortest cyclic gap for strictly separated words when \(k\ge2\). The uniform multiclock and trivial trace bounds give
\[
  |F_{a,\epsilon}-F_a|\le M\min(2,4k\epsilon^2/D^2)
\]
off the time diagonals. Use \(\delta=\sqrt{2k}\epsilon\) and bound this as \(2M\sum_{i<j}\min(1,\delta^2/d_{ij}^2)\), with the kernel weight at \(d=0\) set to one. For each fixed \(t_i\), a cyclic one-dimensional grid has at most two \(t_j\)'s at a given distance \(ma\). The exact sum bound is
\[
 a\sum_{t_j}\min(1,\delta^2/d_{ij}^2)\le a+6\delta.
\]
If \(x=\delta/a<1\), the nonzero terms sum to at most \(2a x^2(1+\int_1^\infty u^{-2}du)\le4\delta\). If \(x\ge1\), put \(K=\lfloor x\rfloor\); then \(2a [K+x^2\sum_{m>K}m^{-2}]\le 2a(K+x^2/K)\le6\delta\). Fix the other clocks and sum all spatial weights to conclude
\[
 \left|\sum_{\mathbf z}(\textstyle\prod_i w_{i,a})[F_{a,\epsilon}-F_a]\right|
 \le 2M\binom{k}{2}\big(a+6\sqrt{2k}\epsilon\big)(L+2a)^{k-1}\prod_i U_i .
\]
If \(k=1\), trace cyclicity makes the filtered mean identical. For unequal filter widths use their maximum in this bound. This estimate is uniform in both spatial volume and physical AP circumference on the indicated charts. It replaces deleting a fixed collar and optimizing its pointwise error, which only gives a fractional power of \(\epsilon\). It works equally for the two sides of a reflected product whenever each entry is an actual trace word; no Gaussian filter needs to preserve a spatial support region to control this **comparison of separated/smeared data**.

Unfiltered data itself loses at most \(M\binom{k}{2}(a+2d)(L+2a)^{k-1}\prod U_i\) when all tuples within temporal distance \(d\) of a collision are discarded: each fixed-time count is at most \(1+2\lfloor d/a\rfloor\). If replacing one completion by another, use twice the bound. Thus the native completed contact defect is not visible to ordinary bounded spacetime testing of this family; slice-normalized probes, distributional contact insertions and divergent operator renormalizations must be handled separately. This does not identify the literal equal-time product.

## Limiting consequence and scope

For countably many finite words in bounded native source labels, the piecewise constant kernels are uniformly bounded on every compact product domain. Separability of \(L^1\) there gives common weak-* subsequences by exhaustion and diagonalization, also in a simultaneous volume/cutoff sequence using compact charts. If tested limits are already given on a dense \(L^1\) family of spatially smeared, collision-separated test tensors, the collar bound yields the same limits for ordinary compact spacetime smearing, independently of bounded diagonal completions. The clock equicontinuity theorem can similarly check separated limits on dense time sets after spatial testing, without requiring microscopic spatial pointwise limits. For finite matrices of smeared reflected tests with support a fixed positive distance from the reflection plane, native graded OS positivity passes wherever it holds before the limit: use the original bounded completed word families and their exact lattice Gram, and compare any omitted collision tuples by the bound above, rather than assuming positivity of a pointwise reordered or filtered rule. The comparison is not a proof of the rest of the reconstruction axioms. Infinite-volume uniqueness, nontriviality, locality of filtered operators, physical field normalizations with diverging \(M_i\), and the contact extension remain distinct inputs; no tuned trajectory or score follows.

[Exact time-grid and coefficient replay](check_ap_native_spacetime_smearing.mjs).