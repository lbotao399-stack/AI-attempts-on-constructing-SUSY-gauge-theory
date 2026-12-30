# Feeding the original tagged terminal

The [registry](registry.md) fixes the joint spectral measure, the vacuum,
both charge families and the physical fields. The application must also
exhibit the particular tags, compact test operations, stress tensor and
odd bounds in
[ActualCommonRNU18Terminal](../mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Terminal.lean).
[TaggedCall](SectorGap/TaggedCall.lean) lists them in `Tagged.Bundle`.
[TaggedSource](SectorGap/TaggedSource.lean) constructs this bundle.
Neither a spectral gap nor a cut of positive radius occurs in its fields.

## 1. Which scalar is read

Write $\phi$ for the sector's plus scalar and $\phi_b$ for the
scalar of the compact chart before rescaling. Let $V$ now denote
the sector reading of the fixed lattice name. We have

$$
 V=b\phi,\qquad \phi^*=c\phi_b,\qquad
 \langle\phi\rangle=z,\qquad z^2=\xi,\qquad
 c\langle\phi_b\rangle=\bar z .
$$

The magnetic ratio and the same ordered word give $t=b^2\xi\in
\mathbb R$ with $t\ge\delta>0$. Consequently $x=bz$ is real,
with either sign. Put $q=\bar b c$. Then
$V^*=q\phi_b$ and $q\langle\phi_b\rangle=x$. In particular $q\ne0$.
Without reality this last reading would give $\bar x$.

The two physical labels in [MeasuredSlot](SectorGap/MeasuredSlot.lean)
are, in the order used by the original client,

$$
 i=(\mathrm{false},\mathrm{lab}(V^*,0)),\qquad
 j=(\mathrm{false},\mathrm{lab}(V,0)).
$$

The first has the smeared chiral scalar action. The second has the
adjoint scalar action and is the original plus reading.
[PhysicalSource](SectorGap/PhysicalSource.lean) proves these identities
on the compact tests and identifies the vacuum point values by the
actual forms. At the origin $G.\mathrm{scalar}(i)=
G.\mathrm{scalar}(j)=x$, including for $x<0$. Thus the original square
is exactly $t$. There is no replacement of the negative sign with a
chosen positive root.

## 2. Preserving the equations while changing units

[ScalarUnits](SectorGap/ScalarUnits.lean) replaces the FZ scalar by
$qX$, its adjoint by $\bar q X^*$ and $c_X$ by $c_X/q$. The anomaly
product, the current $J$ and its stress tensor are unchanged.
The inverse coefficient $-1/(2c_X)$ scales by $q$.
[MeasuredChart](SectorGap/MeasuredChart.lean) transports the actions
and the spin data. [MeasuredCircle](SectorGap/MeasuredCircle.lean)
proves the scaling of the actual separated product and transports the
reference primitive and its estimates. For the bilinear line one gets
$q^2$, **not** $|q|^2$. The separated-point formula is applied before
the inner limit. The centering term uses $qx_0$ when the old mean is
$x_0$.

## 3. The faithful quotient and the density

[TaggedSmear](SectorGap/TaggedSmear.lean) reads each real compact
test on the physical core. With $s$ the label sign, the projections
are $(1+s)/2$ and $(1-s)/2$. They sum to the identity, select the
correct parity and are detected by real compact smears. The original
anchors are singletons at the actual labels. In
[TaggedCharges](SectorGap/TaggedCharges.lean) both source charge
operators first carry the **inverse** descent phase. Restoring that
phase gives the physical operators, and their mixed relation gives
the original derivative with its factor of two. The resulting linear
equivalence from the faithful tagged quotient intertwines smearing,
both charge families, differentiation and the current.

The stress normalization is $\kappa=2$. For example, if $M_{ik}$
denotes the original mixed stress block, [TaggedStress](SectorGap/TaggedStress.lean)
proves

$$
 i\kappa\,\mathrm{traceCorrection}
       =-2(M_{01}-M_{10}).
$$

The full mixed blocks include this correction. The choice of unit
current matters to the raised density.
[StressProfile](SectorGap/StressProfile.lean) identifies
`upperStress (fzStress M.F 2) j 0` with the physical momentum density.
[TaggedWard](SectorGap/TaggedWard.lean) takes an *arbitrary* allowed
compact field smear, chooses a diamond of radius $\rho$ and uses the
stress-charge law with time width $1$ and spatial plateau $2r$.
The prescribed margin gives $2\rho+1<2r$. The test has integral one
in time and the required support in space. The scalar offset in a
label commutes through the identity. This proves the original Ward
statement for the full range of walls. A single convenient cutoff
would not supply that statement.

## 4. Point fields and both odd shells

[TaggedPoint](SectorGap/TaggedPoint.lean) uses uniqueness of the
origin form to transfer the compact reads to the point blocks,
including the full and low-energy readings. [TaggedMotion](SectorGap/TaggedMotion.lean)
identifies the spin factors, velocity, Lorentz action and grading.
[TaggedCircle](SectorGap/TaggedCircle.lean) carries the moving data,
line products and limits to the faithful chart. These steps are needed
because its labels are equivalence classes.

On the scaled chart, normalization, the Ward identity, the nonzero
point value, the cap and the physical circles give `odd_curl_decay`.
The old fixed-window and small-shell estimates yield
`OriginalE4OddShellBound851` via `odd_shell_of_decay` for every Weyl
pair on the **right and left**. The argument is repeated on the
faithful quotient for the two hypotheses in the original client.

## 5. What the calls return

* The initial circle call supplies the gap used in the independent
  [Ward argument](ward-obstruction.md). Its threshold need not be
  retained.
* `Tagged.call` invokes `actualRNU18Terminal` on $G.\mathrm{sector}$
  with the measured point scalar, producing $e$. This is the threshold
  retained in `CheckedSector`. `terminal_of_return` combines its rank-one
  range and spectral support with the registry vacuum and future cone.
  `same_threshold` gives the physical projection and energy inequality
  at this very $e$.
* With the [finite-moment subtraction](plaquette-moments.md)
  or any [other admissible subtraction](matching.md),
  `PairPath.priced_gap` invokes `actualRNU18TerminalFromSource` on the
  same inputs. `AtRegistry` applies the result to the stored bundle and
  retains its threshold $d$, physical inequality, four charges and odd
  excitation. Both cuts act as $v\mapsto\langle\Omega,v\rangle\Omega$
  for every vector. Equality of $d$ and $e$ is unnecessary.
* The [separate continuum theorem](continuum.md) with spectator and
  collision hypotheses remains available if those data are provided.
  It plays no role in deriving the two original tagged applications.

These statements concern the field theory supplied by the programme
and its literal selected U18 representation. They do not identify
the remaining lattice source estimates with consequences of symmetry
or of the H1 theorem.
