# November chiral SU(5): representation, regulated source settlement, and the SU(2) Majorana transplant

Pinned original Lean source:
[986dd35e0c0c930b90b0cd5886fb066ff7126be0](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
The official Comparator receipt and the local source check are distinct:
`verification/acceptance.json` records the official accepted export on
Lean 4.35 default and verified con-ron, from Lean 4.32 source. We checked
16543 file hashes from the published SHA256SUMS, ran the original
`tools/verify --stage-only` successfully for both entry points, and independently reproduced
the representation and finite source algebra below. That is not a fresh
native build of all Lean dependencies or theorem exports.

## 1. Exact representation and anomaly content

The finite link law is already pinned at every physical link:
`GaugeFieldConstruction/ContinuumIngredients.lean:96–104`,
`SixFamiliesAtEveryLink`, and
`GaugeFieldConstruction/LayoutKinVU.lean:99–104`, `MultiSpeciesVU`:
\[
 R_5(g)=I_3\otimes(\Lambda^2g\oplus\bar g).
\]
Three copies of dimensions 10 and 5 really are distinguished; they
are not freely chosen flavor labels after phase election. `Anomaly.lean`
uses \(\overline{X}=-X^T\) on the anti-Hermitian tangent. Its complex
linear extension is \(-X^T\), not complex conjugation (the independent
proof `MatterOrbit.lean:36–49` makes this explicit).

For general \(n\), the antisymmetric projector on \(V\otimes V\) is
\(P_-=(1-\mathrm{Flip})/2\). Let \(J=X\otimes1+1\otimes X\).
Then \(\operatorname{tr}_{\Lambda^2V}J^k=\operatorname{tr}(P_-J^k)\).
Using \(\operatorname{tr}((A\otimes B)\mathrm{Flip})=\operatorname{tr}(AB)\)
gives, independently of diagonalizability,
\[
 \operatorname{tr}J_-=(n-1)\operatorname{tr}X,\quad
 \operatorname{tr}J_-^2=(n-2)\operatorname{tr}X^2+(\operatorname{tr}X)^2,
\quad
 \operatorname{tr}J_-^3=(n-4)\operatorname{tr}X^3+
                  3(\operatorname{tr}X)(\operatorname{tr}X^2).
\]
These are the actual general-dimensional
`YM/CF/Matter/Indices.lean:39–51` lemmas. At \(n=5\),
`YM/CF/Matter/Anomaly.lean:104` proves total linear and cubic zero
and quadratic \(12\operatorname{tr}_{\bf5}X^2\). Polarization gives
the full three-generator symmetric perturbative gauge anomaly tensor,
not merely tests on one diagonal generator. On anti-fundamental
the cubic reverses but the quadratic does not. Per left Weyl field,
with \(T(\mathbf5)=1/2\), the total \(T\) is 6 for three generations;
the conventional one-loop bracket is \(55/3-4=43/3\).
This group-theory calculation is not the proof of the formal
history's averaged fitted running.

For the real adjoint SU(2), in defining-trace normalization,
\[
 \operatorname{tr}_{\rm ad}(\mathrm{ad}X\,\mathrm{ad}Y)
    =4\,\operatorname{tr}_{\bf 2}XY,\qquad
 \operatorname{tr}_{\rm ad}(\mathrm{ad}X)^3=0.
\]
The adjoint acts on traceless endomorphisms by \(X\otimes1-1\otimes X^T\);
the scalar summand is killed, immediately giving both identities.
Thus \(T({\rm ad})=C_A=2\), and **one Majorana equals one Weyl for
this count**, so \(b_0=22/3-4/3=6\), not \(14/3\) (the incorrect doubled
Dirac result). This local perturbative anomaly statement, by itself,
neither proves a chosen finite-lattice Pfaffian orientation nor removes
topological sectors. In the ordinary continuum SU(2) mod-two test
the adjoint has even index \(2T=4\); this is separate from the SU(5)
local cubic Lean field and is not claimed as a replay of its proof.

## 2. What the official fermion/source settlement actually pins

The endpoint `SU5ExactJointSolution.lean:13–34` invokes
`GaugeLimitJoint.common_witness_season_st` and uses the resulting
same history and selected vacuum for handedness, relativistic clauses,
the mixed test and fitted running; four independent witnesses are not
allowed. The finite regulator is not an arbitrary Weyl determinant
with an \(A\)-dependent phase:

* `ContinuumIngredients.lean:108–129`, `WilsonProjectionAndPhase`,
  demands a safe Wilson Hamiltonian, its negative spectral projector
  transported into the actual \(D\) projection, the actual packet
  `Sea D Φ`, the overlap/occupied equation and the specific
  source generator \(a\mapsto c^\dagger\) on the plus half,
  \(a\mapsto-c\) otherwise. It quantifies over **every**
  `Reed.Plain` source in the admitted source algebra. The unit
  phase relating the Grassmann polynomial and actual Fock matrix
  element is common to all those sources at fixed field and frame,
  not chosen independently per source.
* `LayoutKinVU.lean:91–98` feeds `P.bare_chiral` into the concrete
  projector pin. `BifoldPV.lean:97–107`, `GrassRepresentationPV`,
  gets the occupied frame from `Reconstruction.paid_basis`
  and the common source convention from `conventional`.
  The field is restricted by `AcclimatedPV`; `bareViewPV` is
  actually set to zero off this admitted set. This is not an
  all-background full Wilson–Majorana signed-Pfaffian bound.
* `ContinuumIngredients.lean:129–180`, `IntegralReadOnTorus`,
  `BareMeasurementsOnOnePath.on_elected`, `charged_bare`,
  preserve the same top bare action, normalized \(W++Y\) insertion,
  and the same selected phase screen \(Y\), whose integrated value has
  absolute value above \(1/2\) in that prescription. This is a source
  match on the elected trajectory, not a statement that an arbitrary
  Wilson source denominator enjoys the same lower bound.
* `ContinuumPredictions.lean:112–130`, `PriceTheSameFields`, pins
  admissible representatives at arbitrary fixed arity with separated
  supports; the stress tensor Ward identity and specified reflection
  positivity are subsequent clauses in `SU5RelativisticTarget.lean`.
  Neither algebraic anomaly cancellation nor the Fock phase identity
  alone supplies them.

## 3. A finite all-source Majorana bridge that *does* transplant

Fix the adjoint Wilson convention \(K=C D_W\), one independent
Majorana generator per spin-color coordinate, a fixed Berezin order
and \(Z_K(\eta)=\int[d\lambda]\exp(\tfrac12\lambda^TK\lambda+
\eta^T\lambda)\). The overall sign convention of the action can
alternatively be absorbed into K; here the stated sign is tested.
For an ordered even set \(I\), with ordered complement \(J\), in
the declared external-then-internal Grassmann order,
\[
 [\eta_I]Z_K=(-1)^{|I|(|I|-1)/2}\operatorname{sgn}(I,J)
                   \operatorname{Pf} K_{J,J}.
\]
Moving \(\lambda\) past later external sources produces the first
sign; moving the ordered \(I,J\) back to the volume form produces
the second. This is an undivided identity valid even when
\(\operatorname{Pf}K=0\): the test explicitly saturates a rank-two
background where the empty coefficient vanishes but a quadratic
source survives. A determinant match does not provide these signs.
The doubled complex regulator with skew matrix
\(\left(\begin{smallmatrix}0&D\\-D^T&0\end{smallmatrix}\right)\)
has Pfaffian \((-1)^{n(n-1)/2}\det D\); using it as the physical
one-Majorana regulator doubles the matter content. Original source
labels, orientation, Wilson \(\theta\)/spin seam if present, and
oriented Pfaffian must be pinned before pushforward.

The finite blocking source identity is stronger than the empty
observable. With \(K=\left(\begin{smallmatrix}A&B\\-B^T&D\end{smallmatrix}\right)\),
order slow generators \(x\) before fast \(y\), and assume \(D\)
invertible only to display the Schur chart. The unit-Berezinian
shift \(y=z+D^{-1}B^Tx\) gives exactly the fast integral
\[
 \operatorname{Pf}D\,
 \exp\left\{\tfrac12 x^T(A+BD^{-1}B^T)x
    +\eta_x^Tx+\eta_y^TD^{-1}B^T x
    +\tfrac12\eta_y^TD^{-1}\eta_y\right\}.
\]
The last two terms are the essential mixed-source transport and
fast-source contact. The whole coefficient expansion is polynomial
by the original finite Berezin integral, and defines exact
continuation across singular fast \(D\), **not** a bound on its
displayed inverse factors. This reproduces the algebraic part of
an all-source block map in the real representation, not the
analytic RG contraction nor physical gauge integration. The
finite map is gauge covariant when the split is covariant; the
adjoint gauge rotation is oriented \(\mathrm{SO}(3)\) at each
site and has Berezin determinant one over the spin copies.

Proposed first mapped Lean interface: `MajoranaPolynomialSettlement`
should contain the original Wilson–adjoint \(K\), the oriented
all-source polynomial, exact root-to-marked source ordering and
same bare block identities. The later elected-path interface must
supply actual signed source normalization, bounds on the
polynomial source kernels across singular fast charts, the
three-slice/continuum source identification, and the full local
SUSY Ward mass plus supercurrent identities. The chiral SU(5)
overlap phase and its fixed-probe criteria cannot close these
SU(2) requirements by substituting a representation.

Companion `check_november_su5_majorana.py` independently verifies
the group wedge and polarized noncommuting trace identities,
adjoint SU(2) screening, all even source coefficients through
eight Grassmann generators, determinant doubling, singular
saturation, and nine complete sourced Schur polynomials.
No score or Github write.
