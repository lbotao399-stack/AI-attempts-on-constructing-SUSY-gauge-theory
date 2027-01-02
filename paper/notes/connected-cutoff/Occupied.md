# From the native occupied state to ordered gluino insertions

The raw source is taken from the repository's
[occupied-ket calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ad1fa1d2fef8e1e3b09eb80f4c2c5f70e718ecaa/n1/research/native_referee_source_packet118_20261230/PR1639-actual-Flow-occupied-ket-to-target-Berezin-full-source-CAR-annihilator-proof-dec30.md).
Here the derivation uses the right derivative of `Paper.Duality` and
determines the top coefficient by evaluating the reference sea.
All formulas below are finite dimensional. The inner product is linear in
its second entry. The seam can be placed at any chosen cut. We use the
two-link transport and the Grassmann coordinates of `Paper.Target`.

## 1. The two boundary equations

[PhysicalKernel.lean](PhysicalKernel.lean) works with the **positive**
spectral projection $P$ of the Hermitian Wilson matrix $H$, the reference
projection $Q=(1+\gamma_5)/2$, and the real structure $J=C\gamma_5$.
At every regular background,

$$
\begin{aligned}
J^T&=-J, & J^T J&=1, & J^\dagger J&=1,\\
P^T J&=JP, & Q^T J&=JQ, & \operatorname{tr}Q&=6N^4,\\
J(P-(1-Q))&=CD, &&& J(Q-(1-Q))&=C.
\end{aligned}
$$

For the following calculation write $a^*(v)=\sum_i v_i\,\mathrm{put}_i$,
$a(v)=\sum_i v_i\,\mathrm{takeF}_i$. The port's
$\mathrm{remove}(v)$ equals $a(\bar v)$. The bare field is the linear
operator $L(v)=a^*(Jv)-a(v)$. Its anticommutator with $L(w)$ is
$-v^T Jw-w^T Jv=0$, so it extends to an algebra map on the Grassmann
algebra. The auxiliary boundary operator in [Boundary.lean](Boundary.lean) obeys

$$
\begin{aligned}
B_R(v)&=a(Jv)+L(JRv)\\
      &=a(Jv)-a(JRv)-a^*(Rv),\\
\{B_R(v),L(w)\}&=v^T J^T Jw=v^T w,\\
B_P(v)-B_{1-Q}(v)&=L(CDv).
\end{aligned}
$$

On the occupied lines the ket is killed by $B_P(v)$ and the bra by
$B_{1-Q}(v)$. Moving the latter across a word produces the **right**
Grassmann derivative. If $F(x)=\langle\Omega_Q,L(x)\Omega_P\rangle$,

$$
F(\partial_p^R x)=
\langle\Omega_Q,L(x)B_{1-Q}(e_p)\Omega_P\rangle
=-F\left(x\sum_q(CD)_{qp}\theta_q\right).
$$

[RightCAR.lean](RightCAR.lean) keeps the right tail during this induction.
[SourceUniqueness.lean](SourceUniqueness.lean) multiplies by the inverse
Grassmann exponential with kernel $-CD$. The new functional kills every
right derivative. A word missing $p$ is the derivative of that word times
$\theta_p$. The words containing every generator belong to the top line.
Consequently

$$
F(x)=F(\mathrm{top})\,\mathrm{berezin}(\mathrm{gaussian}(CD)x).
$$

This works at singular $D$ and for repeated generators, without any
restriction on parity. [MarkedPolynomial.lean](MarkedPolynomial.lean)
also proves that pair-source differences span every even word.

## 2. Fixing the orientation across ranks

Use the canonical state $\Omega_P=\mathrm{lineOp}(P)\,\mathrm{pairWave}(J)$.
[SeaScalar.lean](SeaScalar.lean) proves
$\langle\mathrm{pairWave}(J),\Omega_P\rangle=\|\Omega_P\|^2=1$
by the determinant identity for the filled state.
[TopScalar.lean](TopScalar.lean) proves that any linear map $T$ annihilating
$L(v)\psi$ for all $v,\psi$ satisfies

$$
T\psi=\langle\mathrm{pairWave}(J),\psi\rangle\,T(\mathrm{vacuum}).
$$

Choosing $v=J^\dagger e_i$ replaces creation by annihilation and reduces
the number of occupied slots by two. This applies to $T=L(\mathrm{top})$
because $\mathrm{top}\,\theta_p=0$. Thus $F(\mathrm{top})$ has the
same value for all $P$. Evaluate at $P=Q$, with $x=1$, to obtain
$1=F(\mathrm{top})\,\mathrm{massIntegral}(N)$.
[Calibration.lean](Calibration.lean) and [PhysicalReading.lean](PhysicalReading.lean)
give the oriented formula for arbitrary $x$,

$$
\boxed{\mathrm{massIntegral}(N)\,
\langle\Omega_Q,L(x)\Omega_P\rangle
=\mathrm{berezin}(\mathrm{gaussian}(CD)x).}
$$

For $x=1$ the overlap equals the signed Pfaffian ratio
$\mathrm{gluinoIntegral}(\mathrm{cut},U,0,0)$.
The proof never cancels that ratio. It can vanish when the ranks differ.

## 3. From the port's actual initial state

[NativePhase.lean](NativePhase.lean) uses independence of the pairing
from the auxiliary unit vector. The two endpoint evaluations in each
difference are identical. This gives zero cost and zero integrated phase
for the initial state. [NativeSea.lean](NativeSea.lean) proves norm one
using the exact compatibility of the Wilson projector with the constant
pairing. Hence the normalization in `Spire.changeM` disappears on its
admissible support.

[Colour.lean](Colour.lean) uses the one-particle map $V$ obtained by
spreading $i\,\mathrm{basis'}$ over sites and spin. The factor $i$ cancels
the negative sign in the symmetric invariant form. With identical cuts,

$$
VV^\dagger=1,\quad V^\dagger V=1,\quad
VJV^T=\mathrm{Cfield},\quad
VQV^\dagger=\mathrm{cutM}(\mathrm{upperP}),\quad
VPV^\dagger=\mathrm{occP}.
$$

[FockTransport.lean](FockTransport.lean) applies the exterior-power signs
in the tensor reindexing. [ReturnMap.lean](ReturnMap.lean) moves the
antiperiodic seam by the quantized sign change on **both** legs.
[NativeRows.lean](NativeRows.lean) identifies the two vectors in target
coordinates. For the vacuum it also works directly with the original
inner product of `mateK` and `changeM`. The hypotheses are the native
size bound `roundZ ≤ size` and `Guard` on the fine gauge field.

## 4. Scope of the integral statement

[NativeDensity.lean](NativeDensity.lean) expands the right hand side of
`Paper.bareDensity` with its parameters separate. Its `firstM` is the
odd scale one. The hard mask with $0<t$ and $2t\le\delta$ implies
`Guard` at the native tolerance $\delta$. The action is the exact
[flow action](GaugeAction.md) with its residual. The orientation
constant cancels **after** integration. This identifies the finite
ordered position sum with `Paper.latticeCorrelation` for the sharp
action at the specified coupling and mixing matrix.

The expansion is checked independently of the full `Paper.Flow` import.
Connecting the named history to these parameters, controlling the
propagated insertions under successive block transformations, obtaining
a common limit and controlling the change to the fixed smooth cutoff
are still required for Step 14. No physical spectral gap is used.

## 5. Bounds on unnormalized insertions

[RawBound.lean](RawBound.lean) uses
$A=L(e_i)$, $A^2=0$ and $A^*A+AA^*=2$.
Thus $(A^*A)^2=2A^*A$ and $A\ne 0$. The $C^*$ identity gives
$\|A\|=\sqrt{2}$. This bound is independent of the rank and volume.

[FieldBound.lean](FieldBound.lean) counts two unit entries of
$C(1\pm\gamma_5)/2$, three colours and the constant subtraction
in the target bilinear. The plaquette coefficient in each strength
component has modulus at most one. Hence

$$
\begin{aligned}
\|L(\mathrm{bilinear})\|&\le 2\cdot 3\cdot 2+6=18,\\
\|L(\mathrm{strength})\|&\le 3\sqrt{2},\\
\left\|L\!\left(\prod_{j=1}^k\sum_m Z_{l_jm}
 \mathrm{latticeField}(x_j,U,m)\right)\right\|
 &\le \prod_{j=1}^k\left(18\sum_m|Z_{l_jm}|\right).
\end{aligned}
$$

[UniformMarks.lean](UniformMarks.lean) includes arbitrary joint position
tests and bounds the integral of the absolute insertion by its uniform
bound times the integral of the nonnegative gauge density. A small
fermion vacuum denominator can still amplify this estimate.

## 6. One step with a marked input

[MarkedKet.lean](MarkedKet.lean) takes the adjoint of the coordinate map
back to the native Fock space after the insertion. The contraction against
`mateK` is exactly `bareReading`. [Beam.lean](Beam.lean) applies
`Spire.shuttle` to an arbitrary vector. The exponential of the scale
generator preserves the reference line. Its eigenvalue there is nonzero
because the opposite exponential gives an inverse. The normalization in
the scale change cancels that eigenvalue.

[GaugeBeam.lean](GaugeBeam.lean) averages over a finite nonempty family of
joint backgrounds, each satisfying `JointB`, and uses the original
`RG.StepData` transition density. At fixed fine configuration the integral
over the coarse configuration and auxiliary labels preserves the input
contraction. [ScalarStep.lean](ScalarStep.lean) proves the scalar Fubini
identity from integrability of the fine contraction and the kernel bounds.
The vector-valued Fubini statement separately requires joint integrability.

[OrbitMark.lean](OrbitMark.lean) pushes the orbit measure back to
the target gauge link measure. For a tame insertion and the size and
cutoff hypotheses of Section 4, `first_marked_step` identifies the
double integral of the transferred contraction with the sharp lattice
integral divided by `massIntegral`. Only `JointB`, the prescribed scale
and size bounds and the `StepData` kernel conditions are required of
the transfer. The left side integrates the scalar contraction over the
fine orbit first.

## 7. The forest and the actual smoothing budget

[RoofMark.lean](RoofMark.lean) removes the factor of two in Section 4
when the smoothing data are available. Let the budget threshold be at
most the threshold used by the smoothing map. On the bare support no
site is flagged at that larger threshold. The locality condition
`Roof.lamp` fixes every link, and `Roof.paid` supplies the guard.
The upper bound on the bare threshold comes from the two budget
inequalities and `Grasp.baseY`.

[ForestMark.lean](ForestMark.lean) uses the original `Forest` type,
`seine`, `scaleZ` and `city`. On an input `denZ` its integrand and its
vector integral agree by definition with `Scree.integrated` and
`Scree.stove`. The joint background bound has exactly the form of
`RocketV.pose`. [ForestLaw.lean](ForestLaw.lean) uses this transfer on
the initial marked ket. After contracting inside the integral, the
vacuum is nonzero and the normalized ordered reading, including an
arbitrary joint position test, equals the sharp `latticeCorrelation`.
For a history the inputs are the two adjacent smoothing maps, the
bounds of `smooth` and `regular`, the kernel and the size estimates.
The proof here takes these data separately.

The scalar integral does not by itself justify passing the contraction
through a Bochner integral. The remaining tasks include propagation of
the marked vector bounds through the full history and the cutoff
comparison at the fitted couplings.
