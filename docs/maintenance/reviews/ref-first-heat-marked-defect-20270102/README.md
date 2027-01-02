# Thermal old role in a nonempty inherited marked bank

Pin original main 4bdfc2e66e84f2767eaf084ee90b821a5eedc810,
Heat blob 811a954fedcb13e86aaf8f6061994c41a71e7e8d §1,4,
first old role packet c18ade28c885476e3259ac107e42bc4aafba32b4.

The native source-only theorem
`ActualOldMarkedBankGrade432` in
`n1/research/dot_actual_old_measured_gram_E1_physical_rows_and_same_fit_20270101/B1SourceOnly/ActualOldExternalMarkedBankCharge432.lean`
requires every value F(I) to have physical charge q(I)=sum_{i in I} q_i.
It is not directly applicable to the thermal regular pair at I=empty:
this pair has charge 2 mod 4, including at free lifted zero momentum.
Therefore a proof using this hypothesis for the whole old bank without
a correction would lose a genuine contribution.

## Exact defect decomposition

For a fixed original external set I, retain each existing exterior
coefficient of signed physical charge q(I)+2e, e=0,1, as F_e(I).
This decomposition is unique if all physical charges have the parity of
q(I). It is NOT an additional physical label, a new selector, or a
doubling of each old occurrence. The originally allowed charge-zero
marked bank is wholly in e=0. The unmarked regular thermal pair is
wholly in e=1. Its scalar trace term lies in e=0.

At the relative heat comparison the relevant sign is the sign of the
formal thermal parameter v multiplying all D_j simultaneously.
Under the mod4 automorphism of the unreduced CAR algebra, each letter
has the original signed charge, and the scalar CAR contraction is
invariant because it pairs opposite charges. All Q_j have charge 0.
Every D_j has charge 2. Thus
  K_j(v)=exp(-v D_{j-1})exp(v D_j)
satisfies R K_j(v)=K_j(-v), where R acts by i^(charge).
The whole ordered same-level K1...Kk Qk...Q1, followed by left
exp(vD0), has the same identity. The exact relative exterior evaluation
is charge-equivariant in the actual paired reference coordinates.
Consequently its even/odd parts in v have charge 0/2 respectively.
The central scalar and every actual read/guard/flag are invariant under
this fermion sign operation. At the original v=1 both pieces are
retained. This argument neither evaluates a new physical source at
v=-1 nor assumes the regulator at v=1 is exactly mod4 invariant.

For an old marked bank with assigned q(I), the two actual parts can be
computed simply by projecting each finite coefficient by its signed
basis charge. If the original marked source at v=0 carried q(I), the
above transformation proves the two-part form for the thermal insertion
and its marked products. No claim is made that every arbitrary original
marked source meets that initial charge condition.

## Exact external label product and radius

Use the actual native `actualEvaluatedExternalProduct`:
  (F*G)(S)=sum_{I disjoint J, I union J=S} sigma(I,J) F(I) wedge G(J),
with the literal scalar Koszul sign sigma(I,J). At disjoint I,J,
q(S)=q(I)+q(J). A product of the e and f parts thus has physical charge
q(S)+2(e+f), where the defect sum is mod2. The product splits exactly
  (F*G)_0 = F_0*G_0 + F_1*G_1,
  (F*G)_1 = F_0*G_1 + F_1*G_0.
The sums on the right use the same original label sign and disjoint-set
restriction. This is a componentwise identity of the original ordered
product, not a commutativity assertion. The native
`ActualOldEvenTotalBank432` hypothesis in
`n1/research/dot_actual_ratio_geometric_guard_and_native_root_reads_20270101/B1/ActualOldExternalEvenBankCommutativity432.lean`
is unchanged because the added charge defect is even, provided the
original q_i parity equals the odd-marker flag.

For each I the radius of F(I), defined by the weighted absolute
canonical coefficients, equals r(F_0(I))+r(F_1(I)): their support
in physical basis subsets is disjoint by charge. Thus, summing the two
product bounds does not generate an artificial factor 2 per inherited
occurrence. More explicitly, for the selected ordered list of actual
old occurrence banks B_j, the exact coefficient in fixed inherited
external S and defect e is the sum over true disjoint partition
S=I_1 sqcup ... sqcup I_n and defects sum e_j=e of one signed
ordered wedge product. At rho <= h,

   sum_e r_rho[(B_1*...*B_n)_e(S)]
       <= sum_{ordered disjoint partitions of S} product_j r_h[B_j(I_j)].

This follows by the triangle inequality, submultiplicativity on
exterior coefficients, and the disjoint coefficient partition in each
B_j. There is no number-of-output-basis factor. The actual marked
heat pairs are unmarked, so for their positions only I_j=empty occurs.
An unmarked bank therefore multiplies the positive partition bound by
its single radius and contributes **no new** external assignment
multiplicity. The original external mark roots and all original marked
assignment guards remain unchanged. A weighted sum over external I
with any multiplicative positive per-label weights is consequently
submultiplicative as well; for a fixed S the displayed stronger
partition formula suffices.

Use the same numbered old keys and outer actual exponent divisor as in
the first old-role packet. The signed slot permutation preserves the
basis charge and its physical grading. The whole startup reduced
thermal comparison remains in old, not in the later first comparison.
Then the literal `actualOldMarkedBranchAssignedCharge432` source
already supports q+t output for arbitrary old charge t; take
t=q_old+2e and retain its original hypothesis of charge-zero later
comparison and graph factor. No projection of the old input onto
charge zero is justified at fixed v=1. A later assertion of sharp
charge must either use this defect accounting or justify an actual
physical cancellation/tuned limit eliminating e=1.

This is an exact correction to the marked heat-role source and a
finite coefficient price, not a global all-role physical integration
bound. It does not prove the odd defect is irrelevant, prove the
original complex mixed likelihood, or change a reference-read score.

## What actually removes charge two at the target

The source `np-D3-relative-fitted-heat-mass-top-charge2-dec27.md`,
§§1–3 at the same original main, obtains a stronger regular thermal
row O(e^-2u poly(b)) and uses the actual free scalar read
h²e^-2u. The original raw mass reference v_N^0=-h²e^-2u therefore
cancels that ONE scalar at lifted zero momentum; it does not cancel
every charge-two coefficient of an unmarked oldE. The paired
comparison is charge zero and cannot alone remove the defect.
With the raw mass also assigned defect 1, a monomial in thermal and
mass insertions has defect equal to their total count mod2; the
ordinary mod4 automorphism flips both parameters simultaneously.
This supplies the precise multivariate charge rule even for mixed
mass/thermal powers. On any physical output of fixed charge, only
the corresponding congruence class of actual assignments contributes.

The cited fit donor states a homogeneous contraction for the
charge-two complement and an o(e^-2u) relative scalar correction on
the actual source, subject to its explicitly unresolved binding of
actual raw scalar extraction. The donor also does not determine the
sign of the fitted deviation. Thus neither disappearance of the
charge-two complement on the full interacting history nor fitted
pointwise positivity is a consequence of the finite grade algebra.
Unmarked mass terms cannot be declared admissible by forgetting
defect 1; they must enter the original relevant mass map with its
specified boundary value and actual fit proof. The charge defect
here is a bookkeeping receipt for that proof, not permission to
add an interaction.
