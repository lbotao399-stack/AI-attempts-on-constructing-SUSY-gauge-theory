# The upstream inputs to mixed Ward normalization on one corrected lattice family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root with GPT-6 workers on
the marked expansion, chiral algebra and magnetic comparison, 1 January 2027.
All prior sources below are pinned to
[main c0acad9ce14bbab6b79b84128e6fcccfd19fa138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138).
The five companion proofs are in this change.

**Construction result.** Under the local analytic hypotheses below, on
the corrected family the two estimates in
[Rapid (1)](overlap_ward_rapid_jan01.md) hold before the numerical
Ward changes. One can use [Rapid §§2–5](overlap_ward_rapid_jan01.md)
for every fixed finite mixed list. No spectral threshold, either
sectorwise or common, enters the argument. No equality of the old
and corrected high-field matrices is required. The proof is relative
to the stated lattice estimates and the indicated reconstruction.
It does not give an unconditional construction.

## 1. Fixing what can be selected together

Use the original positive-exponent SU(2) adjoint Majorana half-overlap
with its orientation and smooth collar, periodic links, four antiperiodic
spin axes, zero angle and trivial imposed center. Call this law A.
At each A period and depth use the corrected fit in
[Trajectory (1)](overlap_antiperiodic_common_dec25.md),
$$
 m=0,\qquad
 \beta_{\rm bare}=x_*-2\kappa
      -\sum_{0\le j<N}(u_{g,j}+u_{f,j})+\sum_{0\le j<N}\Delta_j,
 \qquad \beta_0=x_* .
$$
All increments are those of this fit. In particular the bare
parameters may depend on the A period. The single signed vacuum
and all saturated numerators are retained, including contributions
on the zero-density strata. A local comparison frame acts on
the auxiliary charts. The original raw physical column and its
measure are unchanged.

The following are the input estimates. This identifies the boundary
of the revalidation. In particular none of the five conclusions in
§2 below is required as a primitive estimate.

* Use the [reference correction](../actual_raw_repaired_common_frame_audit_20261231/README.md),
  [C16 common frame and charged refit](../actual_C16_analytic_revalidation_20261231/README.md),
  [C17 marked propagation](../actual_C17_corrected_fixed_order_revalidation_20261231/README.md),
  [C14.2 stopped comparisons](../actual_C14_2_corrected_catalog_revalidation_20261231/README.md)
  and [C18 compensation](../actual_C18_corrected_normalized_source_20261231/README.md)
  under their original hypotheses. In particular the alignment must
  include the two occupied subspaces, all relative paths and actual
  decisions even on failed reads. An equality in distribution of
  each separate frame would not identify the two columns in a subtraction.
* Use the [high-column schedule](../actual_direct_consumer_high_column_revalidation_20261231/corrected-full-schedule-columns-high-readings.md)
  and [fixed-weight marked estimates](../actual_corrected_high_products_joint_sources_20261231/README.md)
  in the precise forms of [Energy §1](corrected_ward_energy_jan01.md).
  These include the rooted sum on arbitrary separated groups, the
  tuned single-label inverse, exceptional support estimates, the flat
  comparison on a protected window, and reflection after cutoff removal.
  The local action uses the actual equation columns, null spaces and
  [thin charge matrices](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md)
  under the hypotheses of [Ring §1](corrected_ward_ring_jan01.md).
  It uses the separated identities and the original divergence
  identities with their numbers. No pure numerical Ward presentation
  has been used to obtain those matrices.
* Use the [pre-cone vacuum argument](../actual_precone_vacuum_and_first_marked_chronology_20261231/precone-actual-magnetic-vacuum-zero-selection.md),
  with the [common-zero correction](vacuum_pressure_common_zeros.md),
  and the original positive-cone, smooth local field and sector
  reconstruction of [Operators](overlap_schedule_operators_dec26.md)
  and [Sectors](overlap_schedule_sectors_dec26.md) on A.
  The magnetic comparison uses the actual common lifted tests,
  rooted transport, terminal stationary estimates and four-mode
  sampling specified in [Nonvanishing §§1–3](corrected_ward_nonvanishing_jan01.md).
  In particular it needs the *whole* canceled marked comparison.
  Merely bounding two uncombined singletons at all scales would
  lose the tuned power.
* Retain the adjoint extensions of the
  [November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
  manuscript blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
  including Proposition 118.6 and Lemmas 118.7, 125.5,
  pp. 954–955 and 1020–1022. This change neither proves that
  manuscript afresh nor checks the entire native regulator program.

Here is the order of selection used in applying the estimates.

1. Fix the support reserves for the original fixed ratio, choose
   $L,h$ and then $x,n_0$ as in [Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md)
   and Trajectory §1. In particular include the terminal sampling
   reserve and one fixed pair of positive tests at this step.
   Use the cutoff subsequence of [Vacuum, Theorem 1](overlap_vacuum_energy_zero_dec26.md)
   before deleting its coupling exceptional set. The countably many
   inner zero sets and the null sets in that theorem and the original
   fit can be deleted together. For a remaining $x_*=x+\delta$ choose
   the bounded-deficit subsequence of A periods with
   $e_{i_n}(\delta)\to0$. Further subsequences preserve these limits.
   This assertion concerns the selected couplings and periods only.
2. In [Common (1)–(4)](overlap_schedule_common_dec26.md) the fixed and
   increasing integrations have
   $a_0^2=a_{s_1}^1,\ a_{N_2}^2=a_N^1,\
   \beta^2_{N_2}=\beta_N^1$. Superscripts here label integrations.
   For the increasing integration list the finite rosters by maximum
   weight, order, number of changed entries and fixed derivative
   requirements. At stage $j$ only finitely many new inequalities
   are imposed. Include the common-lift path reserves, two adjacent
   changes of starting level, one distinguished bad occurrence,
   and the reweighting of emitted scalars of Energy §3. Fix pre-ratio
   data, then the ratio, then pay fixed-ratio costs by delaying the
   two neighboring plateaux. Ratios are powers $L_1^{k(j)}$ with
   $k(j)\mid k(j+1)$. From an infinitely recurring residue at a
   plateau start retain first a cutoff in that plateau, then a
   recurring subresidue for its end beyond all fixed delays.
   This is the recursion in Common §1. At any fixed number of
   requirements only a finite prefix has been discarded. The
   original cutoff subsequence can therefore support all the
   fixed orders. No new fit is made by this operation. The convention
   $a_0=1$ for the local expansion is in increasing-schedule units.
   It does not set the first terminal spacing $1/n_0$ to one in Pair.
3. Put the fixed auxiliary periodic-spin box P with just magnetic
   flux 12 at the very same bare end of every remaining A box.
   Its period $d$ is fixed by Pair (1), even though the A periods
   tend to infinity. Use the scalar per A site at each resolution
   and A-centered columns throughout. Vacuum selection in step 1
   used a different comparison with a period following the A box.
   Bounds from one comparison are not substituted for those of the
   other. Take the cutoff limit at **each fixed A period first**,
   then the selected A period limit. One countable diagonal argument
   suffices for the fixed-level A and P arrays, all finite-dimensional
   projections, orders, rational charts with strict margins, and
   dense tests there. At the first stage take diagonal subsequences
   over the countably many A periods. At the second stage use the
   already obtained limits. The finite-order test bounds extend
   them by continuity. Extra selections for P may refine these
   sequences since the convergent A readings keep their limits.
   Transport of the charged vector in Nonvanishing (2) passes by a
   fixed prefix and a summable tail. The new P comparison needs no
   action of the Euclidean rotation group on P.
4. Form the A field quotient, with its own detector matrix in each
   finite weight. Use the separated supercharge action and the
   original identities of [Sector identities §1](overlap_diagonal_density_charges_dec26.md).
   The smooth-label case of the column estimate precedes the construction
   of smooth operators. The equal-time spatial estimate at distinct points
   in Energy §5 is used **after** their construction. In particular no point-product
   reconstruction is needed to produce its own smooth domain.
   On the countable field and graph roster intersect the full-measure
   sets in [the sector construction §§1–2](../actual_corrected_common_gap_original_antecedents_20261231/corrected-common-sector-and-Uniform-catalog.md)
   and Energy §5. Continuous tests, directions and strictly separated
   point configurations are extended there, not selected separately
   in different vacua. No inverse of an individual sector's detector
   matrix is used. All separating inverses above are on A.

## 2. Output of the five calculations

**High orders.** [Energy (1)–(3)](corrected_ward_energy_jan01.md)
supplies both the free coefficient of a thin cluster including the
empty graph, and the graph estimate for spatial products with total
input weight $\bar\sigma$ and subtraction order $\varpi$,
$$
 \|(1+H_\lambda)^{-l}
    (A_r-\omega(A_r)1-\overline O(D_r^{\rm eq};\delta_0))
    (1+H_\lambda)^{-l}\|
       \le C_l r^{\varpi+1-\bar\sigma-\varepsilon'} .
$$
A subtlety in the printed merge is that the whole and split origins
of one final monomial have different weights. Separate generators
before projection make multiplication and the cover estimate
compatible. The high-order estimate is at every fixed finite order,
with $l$ allowed to depend on it. The free-coefficient bound is
a separate assertion needed for the shell argument.

**Chiral algebra.** [Ring §§2–6](corrected_ward_ring_jan01.md) uses
the latter coefficient and the original charge variation. The
opposite-chirality response in the trace argument fixes
$\bar r\ne0$ without using the chiral expectation being sought.
The interacting curl is $C=qB_*$ for $q=\bar{\mathsf Q}_-$.
In the left-scalar, right-weight-zero and neutral space through
weight six the rank budget is $24-9-15=0$. The incoming rank nine
uses a nonzero extra shell image beyond the eight free ones.
In the spin-$1/2$ component needed for the descendant the
corresponding count is $43-10-33=0$. These are statements on the
centered quotient of the same A law.

**Nonvanishing.** [Nonvanishing (1)–(9)](corrected_ward_nonvanishing_jan01.md)
compares the undivided pair and its one vacuum denominator. Only
the smooth tuned subtraction is needed at this step. Its error
on two disjoint radial shapes is $O(r^{9/10})$. The kernel of
the finite map made of the rotation differences, charge difference
and $q$ is in the incoming image just calculated. The P mean on
this kernel vanishes by the transferred Ward identity. This proves
$|\xi_P-\xi|\le C r^{9/10}$ at the common interior levels and
$\xi=\xi_P>0$ on A. The scalar $1$ must be removed before that
kernel argument. Its P mean is one.

**Descent.** [Two-site descent (1)–(6)](corrected_ward_descent_jan01.md)
uses the graph estimate and the simultaneous A quotient. The
sector value $v$ satisfies $v^2=\xi$ on the common set. The
radial primitive is obtained by taking the closed image of a
finite-dimensional map with the same gradient spinor on each
circle. Keeping its integrated remainder gives an ordinary limit
for the combination even if separate coefficient integrals
diverge. Nine fixed spatial axes suffice at every nonzero
transfer, including null directions.

**Soft curl.** [Soft estimate (1)–(16)](corrected_ward_soft_curl_jan01.md)
derives the small-band bounds from locality and charges before using
the long rays of descent. It then gives the strict odd curl estimate
on the original space by bounded two-copy cutoffs. A localization
error is present at every finite cutoff. A positive average controls
the entire low ball before the cutoff is removed on the other
shells. In the notation of Rapid, $P_E=1_{[0,E]}(H_\lambda)$ and
$D_I$ are the components of the traceless hook of the stress
derivative with its axial improvement. The final bounds are
$$
 \lim_{E\downarrow0} E^{-5}\max_I\|P_E D_I P_E\|=0,\qquad
 \max_I\|P_E(D_I)_{\le t}P_E\|\le c E^{7/2}t^{3/2},\quad
                   0<t\le E\le E_* .
$$
The second subscript denotes a smooth low **transfer** cutoff.
No empty positive spectral interval was invoked anywhere.

## 3. Use in the construction and limits of the result

Insert these two bounds into Rapid (3)–(4), which uses the original
local translation commutator. The enclosing Euclidean test then
uses the original completed translation identity. It retains
coincident spectators. The moments needed in Rapid (10) are obtained
in each good sector, and only the centered singleton combination
in Rapid (14) is integrated. Thus neither a uniform infrared rate
over vacua nor integrability of higher jets in the sector index
has been introduced. The common numerical prescription and the
restored equation contacts in Rapid (15)–(17) are unchanged.

The conditions still external to these five arguments are the
underlying local lattice bounds, including the indicated November
extensions, corrected calibration and marked transport, stationary
magnetic comparison, and pre-normalization positive-energy
reconstruction under their own hypotheses. The result does not
remove the coupling selection, turn the auxiliary P torus into
a physical vacuum, give convergence of a Taylor series in source
arity, or certify an unconditional regulator construction.
The frozen assessment and all spectral ledgers are unchanged.

The finite checks for [merge and powers](check_corrected_ward_energy.py),
[rank and brackets](check_corrected_ward_ring.py),
[magnetic and detector algebra](check_corrected_ward_nonvanishing.py),
and [descent and cutoff controls](check_corrected_ward_descent.py)
are separate from the analytic proofs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
