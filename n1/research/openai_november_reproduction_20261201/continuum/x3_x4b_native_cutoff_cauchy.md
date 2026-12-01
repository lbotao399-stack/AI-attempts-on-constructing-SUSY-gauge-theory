# First non-tautological cutoff Cauchy supplier for native ordered marks

This follows the same positive-time supported dictionary and signed
normalization as x3_x4b_native_schatten_tightness.md. It is a sufficient
inter-cutoff estimate, not a proof that the estimate already holds.
The substantive new estimate is one **centered shell variation** and
a difference of single aligned mark factors, not convergence of
every target correlation assumed separately.

## Trace-factor blocking certificate

At a fixed physical period consider two successive admissible lattice
histories k and k+1, with positive physical transfer and actual AP
partition Z_k. Let an exact coarse transport (with possible isometric
embedding and zero extension) put the original normalized trace
factors on one comparison Hilbert space. Require consistency with the
original aligned marked kernels, full contacts, and the physical
trace for each endpoint. For an isometry this is automatic for products
on the embedded sector, but the existence of a useful almost
intertwining map between actual interacting cutoffs is not assumed
from finiteness. It must be supplied by the blocking theorem.

For a separated k-point physical configuration on a compact K,
allocate each marked slot a positive common fraction eta_i of the
physical thermal circle, small enough to fit inside its preceding
unmarked gap at **both** cutoffs beside its actual finite width.
Complete with residual unmarked slots, so the assigned fractions
sum to one; choose common fractions for the factor comparison.
Fractional powers may subdivide existing positive **unmarked**
transfer segments; they do not define fractional-time marked sites.
One can equivalently use integer steps for a suitably aligned cofinal
dyadic trajectory. Include all residual empty fractions in these
estimates and require the same cutoff-independent \(p_i=1/\eta_i\).
Write \(B^{(k)}_i\) for the complete resulting actual normalized
factor on the comparison space, \(Z_k^{-\eta_i}T_k^{s_i}J_i\)
or its aligned copy, with complete \(J_i\), and for an empty
factor just the corresponding positive power divided by
\(Z_k^{\eta_i}\). Residual fractions may depend on the chosen physical coordinate,
as long as the reference p_i are identical for the two endpoints,
circle time is exact at both endpoints, and M_i, d_{i,k} are uniform
on the compact set. If cutoff rounding affects the residual powers,
treat those powers in their actual positions and estimate their
effect inside the factor difference. This is a clock-alignment
requirement, not an inferred lattice identity.

Suppose uniformly on K that both cutoff endpoints satisfy
\[
 \|B^{(k)}_i\|_{p_i}\le M_i,\quad
 \|B^{(k+1)}_i-B^{(k)}_i\|_{p_i}\le d_{i,k},\qquad
 \sum_k d_{i,k}<\infty .
\]
A telescoping expansion and Schatten Hölder give
\[
 \left|\omega_{k+1}({\cal W})-\omega_k({\cal W})\right|
 \le\sum_i d_{i,k}\prod_{j\ne i}M_j .
\]
Every denominator stays inside its actual endpoint factor.
No comparison of indefinite cross-phase products is used.
Sum on the actual common physical grid or use aligned averaged
cells; for smooth tests off diagonals the weight interpolation
error is bounded by the sup/first derivative norm of the test
times the maximum two spacings, hence summable for a geometric
subsequence. Polarization is unnecessary; all parity words and
mixed reflected components follow from actual norm estimates,
and empty slots can be tested separately before all sources.

**Targeted version.** For the first mixed test it suffices to
prove this just for one finite set of native magnetic and spatial
stress contact-closed factors, one separated physical box, and
one aligned geometric sequence. By the companion result, existing
#53 normalized moments control their endpoint norms in divided
microscopic units. They supply neither a common interacting coarse
transport nor the summable \(d_{i,k}\). Uniform Schatten bounds
alone do not ensure compactness in this inter-cutoff norm.

## Signed conditional alternative not requiring a common Hilbert space

Exact fast-mode integration on each cutoff may instead put the
unmarked and one-mark coefficients on a common coarse coordinate
space as finite signed measures. Keep complementary-Pfaffian
coefficients undivided; in particular a source coefficient need
not be divisible by the vacuum coefficient. For an aligned
complete native word with physical test f, let \(U_k\) be its raw
coarse marked linear functional and \(W_k\) its raw vacuum signed
measure, \(Z_k=W_k(1)>0\). The exact shell increment is
\[
 \omega_{k+1}(f)-\omega_k(f)
 = \frac{(U_{k+1}-U_k)(f)
    -\omega_k(f)(W_{k+1}-W_k)(1)}{Z_{k+1}} .
\]
For a non-tautological sufficient bound on the numerator, prove a
*local decomposition* into bare-shell and source-mark variation
on an exactly matched blocked source book (including contacts).
For example, let a scalar change c_k absorb the vacuum coupling
normalization, choose reference coarse positive control laws
\(\lambda_k\), and prove in a single shell
\[
 Z_{k+1}^{-1}|W_{k+1}-c_k W_k|(1)\le\epsilon_k,\qquad
 Z_{k+1}^{-1}|U_{k+1}-c_k U_k|(|g|)\le\epsilon_k\|g\|_{*,K}.
\]
The total variations above may be bounded through \(\lambda_k\)
after taking absolute values **of the remainder only**, e.g.
through relative L1 or dual source weights. These conditions
can be localized to the open, separated sources with separate
large-field errors using the companion norm packet. They do not
license replacing the physical ensemble by \(|\operatorname{Pf}|\).
The arbitrary c_k cancels in the shell increment exactly, so no
extensive vacuum free-energy subtraction rate is needed.
The endpoint estimate on \(|\omega_k(f)|\) and summability
\(\sum_k\epsilon_k<\infty\) now give normalized Cauchy. It is
also sufficient to bound the centered remainder directly; doing
so can exploit connected-root cancellation when the two absolute
variations separately are extensive. For one source slot, the
single-shell checks must retain unmarked term, linear source
coefficient, and any coincident contact coefficients from integrating
the actual original native source. The #268 scalar conditional
log alone does not give these linear/mixed marked remainders.

This limits the immediate ask to an actual shell bound in one
contact-complete magnetic/spatial-stress class, using one true
signed denominator, rather than a full simultaneous scalar Ward
and OS proof. It is not a completed X3 gate. If only geometric
cofinal cutoffs are treated, state that theorem with its sequence;
an all-regulator cutoff statement needs mesh interpolation or
separate cutoff uniqueness, and outer physical volume uniformity
remains distinct.
