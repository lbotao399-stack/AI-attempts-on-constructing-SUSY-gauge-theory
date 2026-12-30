# Recovering the selected U18 registry

The client here is the [selected application](../mass_gap_u18_actual_selected_E4_application_dec29/)
of #1544. Its three source hashes are checked separately by
[verify.py](verify.py). The missing step addressed here is the construction
of its `ActualRNU18Registry` in the theory returned by disintegration.
The only starting hypothesis of [`continuum`](SectorGap/Continuum.lean)
is `h : SYM T`. In the application this is obtained on a common conull set
from the [programme inputs](closure.md). No registry, field columns,
point realization, separate space of states or value of a gap occurs
in those inputs.

This is a representation of the reconstructed fields by **finite energy
bands**. The entries are operators on the physical Hilbert space and
can have infinite rank. The construction does not estimate a sequence
of finite lattice matrices or prove the lattice hypotheses that produce
`T`. In particular, the construction proceeds from the limiting words
through a preliminary model to a registry. It gives equality of the
physical observations in this direction.

## 1. Bounded columns for an unbounded field

Let $J$ be the physical joint spectrum supplied by the GoT construction,
$E_j$ its orthogonal unit bands, $D$ its smooth energy space and $H$
the underlying Hilbert space. The bands need not be literally cut
differences at zero. We use the positive-integer identity

$$
 J.\mathrm{cut}(n)=\sum_{j<n}E_j,\qquad n\ge1 .
$$

For a core field $F$ with formal adjoint $F^\flat$,
[ColumnCost](SectorGap/ColumnCost.lean) sets
$C_j=F.\mathrm{inputOp}(j+1)E_j$. Every $E_j v$ is smooth and fixed
by the indicated closed cut. Thus $C_jv=F(E_jv)$, even for $v$ outside
the domain of $F$. It would be unjustified to extend $F$ continuously
to all of $H$.

Energy control for the shifted powers on $E_jH$, followed by the
core-field estimate for $(1+P_0)^r F$, gives
$ \|(1+P_0)^r F(E_jv)\| \le C(1+j)^m\|v\| $ for some $m,C$
depending on $r,F$. The power is itself a core field, with formal
adjoint proved by induction, so the order of this composite is
important. [FullColumn](SectorGap/FullColumn.lean) converts the
output estimate into the two bounds demanded by the old registry,

$$
 \|C_j\|\le K(1+j)^p,\qquad
 (1+k)^r\|E_k C_j\|\le L_r(1+j)^{m_r}.
$$

The proof at $k=0$ uses contraction and the zeroth energy norm.
Only positive $k$ use the inverse cost of a band. The constants in
the second inequality are independent of both band indices.

For $x,y\in D$ the partial sum paired with $y$ is

$$
 \left\langle\sum_{j<n} C_jE_jx,y\right\rangle
   =\left\langle\sum_{j<n} E_jx,F^\flat y\right\rangle .
$$

Summability on the left and strong exhaustion on the right identify
the sum with $Fx$ by density. Repeating for $F^\flat$ gives equality
of the full core fields. This step uses no continuity of $F$ for the
Hilbert norm and no interchange of unbounded operators and limits.

## 2. Point fields and adjoints

The old point form $P$ is known by its readings. For an arbitrary
extension of its block off the input and output bands, continuity in
the point variable need not be given. [PointColumn](SectorGap/PointColumn.lean)
uses only

$$
 D_{jk}(x)=E_jP.\mathrm{block}(x,j,k)E_k .
$$

Evaluate the rectangular expansion of the old reading on $E_j u,E_k v$.
Once the truncation exceeds both indices all but one term vanish. This gives

$$
 \langle u,D_{jk}(x)v\rangle
  =P.\mathrm{read}(x,E_j u,E_k v).
$$

Thus the new block is weakly continuous and satisfies the same
polynomial cost by contraction. For smooth vectors the old and new
partial rectangles now agree term by term, so uniqueness of the
limit recovers **every** point reading. The block adjoint follows
from the adjoint identity on this pair of smooth vectors. The
smearing requirement uses this identification together with the
column calculation. There is no formal substitution of a delta
function for a compact test.

## 3. The physical generators

[ChargeColumn](SectorGap/ChargeColumn.lean) first proves that a field
and its formal adjoint which preserve each low-energy subspace
commute on the core with the corresponding projections. Both directions
are used to kill the cross terms. Taking differences of consecutive
positive partial sums, with a separate first-band case, gives

$$
 E_k C_j=\mathbf{1}_{k=j} C_j .
$$

This supplies the diagonal registers for each $Q_\alpha$ and
$\bar Q_{\dot\alpha}$. The momentum register is the one already
defined by the joint spectrum. Its derivative formula identifies
all four components with the same translation generators on $D$.
[ChargeLaws](SectorGap/ChargeLaws.lean) tests the chiral and mixed
anticommutators on vectors $E_kv$ and proves the required bounded
block identities, including the bispinor coefficient.
[GradeColumn](SectorGap/GradeColumn.lean) performs the corresponding
calculation for the grading, the odd charges and the homogeneous
field columns.

## 4. Covariance, cyclicity and the ground projection

* [Poincare](SectorGap/Poincare.lean) uses nondegeneracy of the
  translation characters and the duality formula to prove additivity
  and real homogeneity of the action on momentum. Finite dimensionality
  gives the continuous linear map. Its induced action agrees with the
  original one.
* [LorentzTest](SectorGap/LorentzTest.lean) identifies the push of a
  compact test by change of variables with the actual determinant,
  then transports translation, Lorentz and central action on each
  smear. [Bare](SectorGap/Bare.lean) uses the actual first descendant
  on the vacuum as a nontrivial odd smear.
* [WordDensity](SectorGap/WordDensity.lean) applies
  `LatticeDag.Sectors.countableWords` to the identity realization.
  Approximation in the zeroth norm and density of smooth vectors give
  separability. [WordRoster](SectorGap/WordRoster.lean) uses second
  countability and cyclicity to choose a sequence of compact words
  whose **linear span** is dense. The entries really are words in
  the newly assembled fields.
* The identity at energy zero in `Register.zero_word` follows from
  the vacuum projection of the preliminary, already disintegrated
  sector. It is proved before any positive gap. There is no claim
  of a one-dimensional ground space in the full mixture.

## 5. Using the resulting sector

[`Register.registry`](SectorGap/Bare.lean) fills the original record.
[RegisteredModel](SectorGap/RegisteredModel.lean) proves coincidence
of the Poincaré action, point readings and core fields. It attaches the
unit current to the existing spectrum and the new sector. The second
model carries an actual equality

$$
 A.M.Z=G.\mathrm{sector},\qquad
 G:\mathrm{ActualRNU18Registry}\ A.M.J\ (\mathrm{Lab}\ T)\ \mathrm{SL2}.
$$

The frame, radial expansions, Ward data and [tagged source](tagged.md)
used for the terminal are built on this second model. This order
prevents an existential construction of a registry on one sector and
an application of the gap theorem on a different one. Both field
labels and both signs of the measured scalar are tracked in
[RegistryScalar](SectorGap/RegistryScalar.lean).
