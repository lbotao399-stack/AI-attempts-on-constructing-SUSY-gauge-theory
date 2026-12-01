# X3/X4b: normalized Schatten moments suffice for separated source tightness

Pinned native dictionary: [#268, head 67167043](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md);
[actual signed collar and subpole moments](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/X2B_ROOTED_COLLAR_RELATIVE_NORM.md).
This theorem gives a source-moment supplier for the positive-time
supported domain; no literal fixed-plane fermion algebra is added.

## 1. A full-circle source bound using the actual denominator

At one regulator take the complete positive physical transfer T, AP
normalization Z=Tr(T^N), and omega(B)=Tr(T^N B)/Z. A source word on
this circle (ordinary or reflected) is assembled from native marked
blocks J_i with lengths d_i and intervening empty gaps. A local spatial
multiplication mark has d_i=0 and is the exact coherent cut operator V_i.
If two pins coincide into a single coherent source, use the actual
completed block, not the product of dressed operators. Electric
clovers use the actual ordered width-two J_i retaining both kinetic
leaves, not a spatial multiplication formula.

Cyclically write the ordered trace as Tr(prod_i T^{s_i}J_i),
where s_i is the preceding unmarked gap of this block. If necessary
split empty parts into additional blocks J_i=I. Put
\[
 p_i=N/(s_i+d_i),\qquad
 M_i=Z^{-1/p_i}\|T^{s_i}J_i\|_{p_i}.
\]
Every fraction uses the original elapsed transfer time; in particular
\(\sum_i (s_i+d_i)=N\). Generalized Schatten Hölder gives
\[
 |\operatorname{Tr}(\prod_i T^{s_i}J_i)/Z|\le\prod_i M_i.       \tag{1}
\]
For gaps with s_i+d_i=0 use the bounded-operator convention p_i=∞
where it is legitimate. If a genuinely nonlocal electric block is not
bounded relative to the thermal transfer, (1) requires its stated
Schatten input; it does not follow from the vacuum thermal trace alone.

**Exact local reduction.** For d_i=0 and p_i>=2,
\[
 M_i^ {p_i}\le \omega\big((V_i V_i^\dagger)^{p_i/2}\big).        \tag{2}
\]
Indeed \(\|T^{s_i}V_i\|_{p_i}^{p_i}=
\operatorname{Tr}(T^{s_i}V_iV_i^\dagger T^{s_i})^{p_i/2}\).
Araki–Lieb–Thirring with exponent p_i/2 bounds this by
\(\operatorname{Tr}(T^{s_ip_i}(V_iV_i^\dagger)^{p_i/2})\).
The opposite orientation uses \(V_i^\dagger V_i\) instead. For
p_i<2 split off a long empty part as an identity factor to make
the retained preceding gap no larger than N/2. Identity blocks
obey exact M_i=1, not a dimensional bound. Thus no inequality between
noncommuting powers of distinct transfers occurs. All operators act
on the compact Gauss projected Hilbert space. For a gauge-invariant
fiber power, functional calculus commutes with restriction to the
physical gauge sector. The thermal expectation on the right side
is positive although its signed fixed-field Pfaffian integrand
need not be.

Let spacetime points lie in a compact subset of the strict ordered
time configuration (including the opposite reflected times). Fix a
positive physical temporal separation, smaller than all intervals
between blocks and from both reflection cuts. At fixed physical period
the ratio s_i/N is then bounded below for small cutoff, and p_i
is bounded by a constant depending only on that compact set and
volume. This is why the existing local moments may be used: neither
p_i grows with N nor a gain of order 1/N from a microscopic empty
collar is spent. Distinct marked points located on the same time
slice but in different spatial regions are not silently included
in this strict separated assertion.

## 2. Interacting application within the existing supplier's units

For native spatial multiplication marks use the full original
coherent local pin. By the pinned bounded-fiber estimates, for every
fixed degree in divided spatial magnetic clover factors and every
fixed spatial contact-compatible word admit
\[
 VV^\dagger,\ V^\dagger V\le C_d(1+B(U))^d I,\qquad
 B(U)=\beta\sum_{P\in M}(1-q_P(U)).
\]
Here M has fixed fine cardinality, and degree d and group/color
normalization are fixed. Include a spatial gauge stress only when
its genuine relative cut operator has this bound (e.g. the stated
fixed spatial plaquette stress). This is a finite coherent source
bound, not a bound on the full spacetime stress or electric
supercurrent. The strict subpole, compatible cubic signed pressure
and AP seam comparison pinned in #268 bound all fixed moments
of 1+B in the **original** AP normalized law. Order-monotonicity
of scalar thermal Lp norms, applied to the spectral measure of a
positive mark, lets one use any fixed integer r≥p_i/2 on each such
compact set; equivalently the scalar polynomial domination proves
the same bound. Therefore (1) is uniformly bounded for arbitrarily
fixed finite ordered products of these marks, including mixtures
of odd and even marks and genuine coincident contact blocks
counted as one mark. This does not assume an independent Pfaffian
positive at every gauge field, and permits complex source tests.

**Exact inherited regime.** The two #53 results are used at
e06f7e5fc21501a25af30fe8ba3a90ac63f25271 on a cubic torus with all
four periods N, beta=4 log(N)/K for fixed K>0, a fixed 0<b<b_pole,
and -b/beta <= m <= 0. The torus tiles by L^4 cubes with
sqrt(beta)<=L<=2 sqrt(beta) and N/L even; a cofinal example is
N=3*2^j with the smallest power-of-two L above sqrt(beta).
The physical AP-time, real spatial seam is one of the sixteen
covered real seams. Transfer Hölder itself allows rectangular
time periods and either orientation of each slot; the imported
moment estimate here does not. No inference at a critical mass
sequence failing the strict subpole margin is made.

There is also an absolute joint large-field truncation estimate.
If P is a spatial bad-plaquette event at the same multiplication
cut as V, P commutes with the entire fiber contact block. Replacing
one V by PV reduces its normalized factor in (2) to at most
\[
 C_{d,p_i}\ \omega(P(1+B)^{d p_i/2})^{1/p_i}
 \le C_{d,p_i,r}(\beta\delta)^{-r/p_i},                         \tag{3}
\]
when P is the event a marked face exceeds delta, beta delta ≥ 1.
Apply the scalar pointwise bound \(P\le (B/(\beta\delta))^r\)
and integer moments of B; geometric expansion costs only the number
of word slots, not the number of lattice positions. For any fixed
target polynomial suppression choose r once using the compact-set
bound on p_i, with no source Gram lower bound required. A scalar
signed combination may still have a vanishing denominator if one
takes later divisions; (3) is a normalized **absolute** estimate.
No cutoff can be slid across an electric derivative using (3).

## 3. From normalized marks to smeared X3/X4b compactness

Freeze a renormalized source dictionary and reflection convention on
the **same** admissible history. For each source type, suppose its
actual continuum-scaled mark (including field renormalizations,
subtractions and original contacts) has a uniform M_i in (1) on
each separated compact set. Sufficient estimates for a spatial mark
are the normalized power moments (2), one orientation for each
reflected end, and for a genuinely kinetic mark the stated relative
thermal Schatten norm, not a divided bare current. This condition
can be replaced by corresponding summed-in-position Hölder estimates
for smeared marks; pointwise is a clean sufficient condition.

Use the physical normalization \(a^{4k}\) of a k-point sum, where a
is the actual spacing. On compact subsets of the strict ordered
time configuration, bound the complex joint source pairing by
\(C_K\|f\|_\infty\), uniformly for lattice-sampled f: by (1) the
total variation is at most a constant times the counting-cell
volume of K. Each fixed-period sequence now has joint subsequences
for all native finite words and joint mixed reflected pairings
by weak-* compactness on a countable compact exhaustion and a
countable dense continuous test set. Consistency on overlaps
is tested against compactly supported tests; the uniform sup bound
allows passage from the dense tests to all such tests. For an
all-cutoff fixed-period limit, add Cauchy on the dense set (or
uniqueness of every cluster point). Boundedness alone cannot
upgrade this to convergence. To extract a later volume subsequence
rather than a cutoff subsequence requires the analogous bounds
uniform in physical volume on compact tests; the fixed-period
constant may blow up, as p_i depends on N/s_i. Do not interchange
these two requests. A later volume-extraction proof may need a
localized normalization different from the whole-circle bound.

On reflection-positive times, use the original order-reversing
adjoint before smearing. Every finite G_ij pairing on the admitted
core follows by smearing (1) in both history variables, then
assembled from the **same** cutoff subsequence. The finite AP
identity is one joint PSD Gram, its mixed parity entries are
zero, and no extra odd-odd swap occurs. PSD and parity survive
entrywise limits. Histories whose supports approach internal
time collisions or the reflecting plane require additional
control; this theorem only closes the positivity passage **if**
the claimed domain is reached. It does not prove Euclidean
covariance, locality, physical charge or contact continuity.

### First actual unresolved estimate

The existing subpole data establish the boundedness/tightness
ingredient for the stated separated **microscopic divided spatial**
subfamily, on their exact compatible periods and mass window.
They do not show the canonical powers of a and all interacting
renormalization factors are compensated on the critical X2
trajectory. Obtain a uniform normalized M_i or a summed substitute
for (first) one full physical renormalized stress and supercurrent
slot, with both electric orientations, then show Cauchy for one
joint mixed test in that same hierarchy. No conclusion about
the continuum full source, physical Ward sign, or gate credit.
