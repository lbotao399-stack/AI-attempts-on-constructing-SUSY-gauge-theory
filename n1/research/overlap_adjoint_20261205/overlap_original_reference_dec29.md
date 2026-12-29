# From a measured spin shell to both original curl bounds

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B2, H1.E4, U13 and U18 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input `a8d2dadc372ed91f935578c1fc8863222902d382`. The application concerns
the fitted massless adjoint SU(2) half-overlap, periodic gauge field,
four antiperiodic spin axes and the original signed denominator.
The [Lean theorem](OddShell/OriginalGap.lean) is conditional on the
continuum inputs below.

* [Kai Xu v2](https://arxiv.org/abs/2612.20720v2) §§4–8, Appendices B–E,
  source SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
  [Curl (9)–(13)](../mass_gap_20261227/gap_curl_locality_dec27.md)
  `245ece04edc5cc37323482d22c8e54d2e7b28239`.
* [Reference packet](../mass_gap_h1_actual_literal_old_B7_same_source_20261229/NativeOriginalB7LinesFromReferencePacket948.lean)
  `da5192cdc8dc70066f2f1b2db7e7bd384c8fc83d`. The boost, tensor ray
  and surface arguments adapt `NativeOriginalB7BoostCompatibility947`,
  `NativeOriginalB7TensorRay947` and `NativeOriginalB7LinesFromSurface947`
  of the same directory.
* [Terminal source](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/NativeOriginalE4SourcePacket948.lean)
  `1713db61765a500e31bb9a065d6d1dd457495941` from
  [#1486](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1486),
  [its outstanding estimate](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/SOURCE.md)
  and [the receiver](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/OriginalE4OddShellTerminal851.lean)
  `cad961a360989ef24d2e8153d495f84aa9689f75`.
* [RatioOdd](../mass_gap_h1_native_point_transfer_20261228/RatioOdd.lean)
  `b15ac340e6860984374e57b42a3835df15bcb4b2`, Shaoyang Guo and GPT-6.3 Astra.
  [OddCurlFromCircles](../mass_gap_h1_odd_curl_from_circles_20261229/OddCurlFromCircles.lean)
  `e48dfe1fcc9346c903ad22104673377742ea4fab`, Li Botao and Claude Opus 5.6,
  [#1524](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1524).
  [Point sampling](../mass_gap_h1_physical_point_global_20261228/ActualPointWindowEq13.lean)
  `2237ea7da2eaf4be424f2aade7aa90d0176d833d`.

## 1. Removing the extra dotted action

Use the [two hook frames](OddShell/AnomalyOrbit.lean) in their own
orientations. For Weyl columns $x,y,u$, the polarized current $j(x,u)$
and the two polarized actions $Q(x),q(u)$ in each frame obey
$$
 Q(y)j(x,u)-Q(x)j(y,u)=(x^0 y^1-y^0 x^1)\,q(u)X .
$$
This follows by expanding the four terms in the two current slots.
Applying the real spin action and setting $x,y$ equal to the two
basis columns multiplies the right side by the determinant, one.
For the rotated minus original anomaly the $q$ action therefore
vanishes. The complementary action vanishes by chirality. The
mixed anticommutator is twice the corresponding translation, so all
four translations annihilate the difference. Its vacuum reading
is zero by invariance of the same vacuum. [StationaryZero](../mass_gap_h1_native_point_transfer_20261228/StationaryZero.lean)
with compact test detection gives zero. [AnomalyFixed](OddShell/AnomalyFixed.lean)
applies this calculation to $X$ and $X^\star$.

In the [real tensor law](../mass_gap_formal_20261227/XuGap/TensorLaw.lean)
each field has finite basis support, even with arbitrary multiplicities.
[TensorWords](OddShell/TensorWords.lean) expands its orbit in products
of spin entries and their conjugates. For either triangular shear
with desired complex entry $w$ put the two entries on the polynomial
line
$$
 \frac{\bar w}{2}(1+\mathrm i t), \qquad
 \frac{w}{2}(1-\mathrm i t).
$$
They are conjugates on the real axis. At $t=\mathrm i$ they are $0,w$.
[PairLift](OddShell/PairLift.lean) tests each finite expression with all
algebraic linear functionals. Polynomial equality on the real axis gives
linearity and all [seven identities](OddShell/DottedAction.lean) at
$\mathrm i$ for the two charges, the current, both anomalies, the
quartic tensor and the pure tensors. This continuation acts on field
labels. It requires no analytic continuation of Hilbert-space boosts.

For matrix entries $a,b,c,d$ with $ad-bc=1$ and $c\ne0$,
[ShearGeneration](OddShell/ShearGeneration.lean) uses
$$
 \begin{pmatrix}1&(a-1)/c\\0&1\end{pmatrix}
 \begin{pmatrix}1&0\\c&1\end{pmatrix}
 \begin{pmatrix}1&(d-1)/c\\0&1\end{pmatrix}
 =\begin{pmatrix}a&(ad-1)/c\\c&d\end{pmatrix}.
$$
For $c=0$ add the first row to the second, use the pivot $a\ne0$,
then undo that shear. Acting successively with the two inverse frames
gives the identity on each pure power, hence on every field. This
constructs the [dotted frame](OddShell/PhysicalFrame.lean). Two
real spin lifts with the same matrix have equal actions on every
field by `TensorLaw.factors`. [BoostLifts](OddShell/BoostLifts.lean)
uses this equality for the rotated forward boost and the rest-frame
boost. The group-to-matrix map may have a kernel.

## 2. Same field and same stress

[OriginalInput](OddShell/OriginalInput.lean) records the measured
rotation shell, Cartan calibration, real spin action, grading and
central rotation, the special tensor, separated tests, ordered operator
product expansion, angular action and translation, probe Ward law,
the integrable coefficient and the three spatial remainders.
[WilsonIdentity](../mass_gap_formal_20261227/XuGap/WilsonIdentity.lean)
here includes the scalar, unit, chiral relation **and** nonzero squared
mean. Two tables may differ if their constant-mode readings agree
for all logarithmic radii. Testing the finite part on the common
separating family identifies their collisions.

[MeasuredUnit](OddShell/MeasuredUnit.lean) evaluates a compact unit smear
on the normalized vacuum. Translation invariance gives its multiplier
$\int f$. [MeasuredLines](OddShell/MeasuredLines.lean) puts the gradient
and the two logarithmic columns at half the spatial displacement
before selecting a transverse null ray. The measured shell is
transported by §1 on that same field. The two physical circles
follow in [MeasuredCircles](OddShell/MeasuredCircles.lean).

[TaggedPacket](OddShell/TaggedPacket.lean) uses real compact test
separation and existence of even representatives. It recovers the
unique linear even projection, the common field equivalence and the
normalized chart at $\kappa=2$ for the packet's own dagger.
The original tagged charges, current labels, conjugation, full stress
blocks and compact translation Ward identity are inputs.

## 3. The original window quantifiers

For either odd curl and each polarization, use `odd_curl_decay`
from #1524. Its point estimate follows from the independent profile
argument. The import closure of `D4Bridge.RatioOdd` has 1,183 modules
and contains none of the supplemental sources. For the compressed
curl $C(E)$ the input to [FixedPadded](OddShell/FixedPadded.lean) is
$$
 \lim_{E\downarrow0}\frac{\|C(E)\|}{E^{9/2}}=0.
$$
For a positive sequence $e_n\to0$ and fixed nonnegative window
numbers $j,k$, the common padded cutoff is $E=e_n(2+j+k)$. Thus
$$
 \|e_n^{-9/2}C(E)\|
  =(2+j+k)^{9/2}\frac{\|C(E)\|}{E^{9/2}}\longrightarrow0.
$$
[Point sampling](OddShell/PaddedRead.lean) identifies the measured
row on every input vector. The zeroth Schwartz estimate multiplies
this norm by a fixed weight integral and a fixed test seminorm.
For each iterated time derivative the test still has compact support.
Choose the positive tolerance
$$
 \frac{1+j+k}{(1+|j-k|)^3}.
$$
[The resulting constant is one](OddShell/PaddedFamily.lean) for
every pair. The index after which the inequality holds can depend
on the pair. Restrict the eventual statement to any cofinal
ultrafilter. For the conjugate label use the physical adjoint
and equality of the operator norms. The second test uses the
involution and compact support of its conjugate.
[PaddedConjugate](OddShell/PaddedConjugate.lean) proves the literal
`OriginalE4OddShellBound851`. This argument appeals to the independent
point theorem, so it does not require a uniform interchange of a
window supremum with a limit.

[WardPacket](OddShell/WardPacket.lean) enters the original terminal
theorem with these two proofs and also gives the $E^{-5}$ limit on
the actual tensor labels. With $\Omega$ the supplied vacuum, $H$
the energy and $p$ in the joint support, the same $d>0$ satisfies
$$
 \mathbf1_{[0,d]}(H)v=\langle\Omega,v\rangle\Omega,\qquad
 p=0\quad\text{or}\quad
 p^0\ge0,\quad (p^0)^2-|\mathbf p|^2\ge d^2 .
$$
The ground energy and supersymmetry equations use the supplied
continuum sector. The regulator estimates, sector construction and
physical realization of the assumptions in §2 remain open here.

## 4. Replay

Use Lean 4.19.0 (`6caaee842e94`) and the package libraries of the
[pinned project](../mass_gap_formal_20261227/lake-manifest.json).
Set `LEAN_PATH` to the built package libraries only. From the repository
root, choose a new output directory.

```sh
python3 -I -B -W error n1/research/overlap_adjoint_20261205/OddShell/verify.py \
  --out "$scratch/odd" --jobs 3
```

The input plan contains 1,971 existing modules with 7,012 reports
and 30 new modules with 79 reports. Its SHA-256 is
`06e8a442490401f3f6baa2e1a17d6da39236ce48d1faa31879ce9bfeb7c228dd`.
The [driver](OddShell/verify.py) stages source bytes, checks imports
and declared reports and runs `lean -j1 --trust=0` per module. A
second check reads every new report through `OddShell.OriginalGap`
alone. The two `ring_nf` suggestions of `NativeOriginalB7PhysicalParts948`
are accepted only with the exact original output hash. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.
