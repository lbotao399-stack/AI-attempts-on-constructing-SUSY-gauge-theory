# Review of the laboratory expansion and the shared gradient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the 23 theorems in nine new modules at
**50c38720271b572412b94456256cbd080f2e7db6**,
tree **8236e7b431181d50453a71fa529cb5a2be9ab919**,
parent **b572af007e35895bd36dbac445dfe1516d2866f7**.
**H1 remains open. No score change.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 151–170, 799–815, 833–847, 905–954, 1009–1018, 1044–1065,
1634–1654 and 1678–1702.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## Transport to the reference axes

At Doppler factor one the momentum action preserves energy and invariant
mass. Thus it preserves spatial norm and the forward-cone indicator in
the time component of momentumSymbol. The implementing unitary $W$
commutes with every energy cut $P_c$ and truncated power
$J.\mathrm{powerCut}\ m\ c$ of the shifted energy for the given joint
spectrum $J$. For a weighted kernel $D$, restore multiplies by this power
on both sides. For every exponent $m$,

$$
\begin{aligned}
\|WDW^{-1}\|&=\|D\|,\\
W\big(J.\mathrm{restore}\ m\ D\ c\big)W^{-1}
&=J.\mathrm{restore}\ m\ (WDW^{-1})\ c .
\end{aligned}
$$

For $c>0$ coherence removes the extra compression in axesAt.
WilsonWord.rotate conjugates the basis operators and remainder,
preserving coefficients, local integrability, measurability and decay.
The same finite part commutes with conjugation on the integrated word.
SegmentTurn.reference uses the fixed component laws and inward
coherence at every $t\ge0$. LaboratoryRay.complete therefore uses
one laboratory word $M$ and its exponent $m$ in both frames.

ScalarIdentity and normalized compact smears give even parity and
the matrix entry $\langle i,l\rangle$ of the unit $\mathbf1$ on smooth
vectors $i,l$. Unitarity fixes its weight at zero. For scalar $s$,
subtraction value $v$ and reference fluctuation $f$, the component law
for $s-v\mathbf1$ with image $f$ gives that for $s$ with image
$f+v\mathbf1$ on the inward line.

SpinFrame.component.low transfers a laboratory bound with the same
constant given target parity. **SpinFrame.line is a separate constructor**.
It takes separation, component laws, reference parities and laboratory
powers $2,5/2,5/2,3$ for the fluctuation, current, one-form and curl
primitive. LaboratoryCircle still requires a LineFrame for each ray.

## Quantifiers and the integrated gradient

For unit spatial momentum $w$ with $w^0=0$, the half displacement
$x=\operatorname{spatialPart}(w)/2$ is nonzero. For $t\ge0$ the sites
$e^{-t}x$ and $-e^{-t}x$ are distinct. The uncentered logN is linear
in the dotted spinor $r$ there. For the supplied UnitGradient $K$,
its hlin field assumes

$$
(K.\mathrm{ray}\ r).\mathrm{field}\ t=K.\mathrm{lin}\ t\ r.
$$

Expanding $r$ in spinUnit 0 and spinUnit 1 then gives WilsonAlong
for every $r$ from the two column equalities at the same energy
power $n$. The construction still needs the common linear family.

LaboratoryCircle fixes $K$, the finite part $L$ and $n$ before the
transverse ray $u$. CircleInputs.physical uses the full fundamental
and angular contributions plus the restored integral of $K.\mathrm{ray}$
with $L$ and $n$. PhysicalCircle.rooted adds the centered outer
integral to this linear map before choosing $u$ or the test. Evaluation
at $\bar u$ therefore uses **one gradient per circle**. The complement,
curl, frame, charge, mean and angular witnesses, $M$ and $m$ may vary
with $u$. The global theorem allows $K,L,n$ and the angular data to
vary with $w$, keeping $s,\mathbf1,v$ fixed. PhysicalCircles.both
uses adjunction and real tests to obtain the reflected root
$\bar v\,\mathrm i$ without a second supplied family.

## Remaining premises

MultipletChart.gap_of_laboratory invokes gap_of_physical_circles
in the supplied sector. With vacuum $\Omega$, positive threshold $e$
and momentum $p=(p^0,\mathbf p)$ in the joint support of the vector
spectral measures $J.\mu$, its conclusion for the truncated first
energy moment $J.\mathrm{HP}\ e$ is

$$
\exists e>0,\quad J.\mathrm{HP}\ e=0,\qquad
\operatorname{ran}P_e=\mathbb C\Omega,\qquad
\forall p\in\operatorname{jointSupport}(J.\mu),\quad
p=0\ \lor\ e^2\le(p^0)^2-\|\mathbf p\|^2 .
$$

The theorem assumes $v\ne0$ separately. CollisionDescent carries
its own unit and scalar $\xi$. Their identification with the centering
unit and $v^2$ is unproved here. Normalization of the complementary
spinor alone does not fix its determinant pairing. The moving-site
laws, rotation shell, collision descent, angular and stabilizer
hypotheses, sharedRay convergence, point axes, dotted matching and
Wilson inputs remain substantive premises. The spin and cap lifts,
axial covariance, real tests, adjoints, stress identity, tensor matching,
self-conjugate labels, operator and Ward locality and StressSystem
also enter as inputs. This is a conditional reduction.

## Frozen evidence

At the proof commit the [entry point](XuGap.lean)
**ee666210c1723381553f1606bfce4db091df06b1** and
[evidence](evidence.json) **de46ae3f5f726f881134b38b4c13653f90832b7f**
were unchanged. Commit **2fad1caa6024bee7031ecd9397204efe48cffc74**,
tree **116d0a5699a75f75e3a40cb28f6c32a2c4b61227**, added only the
LaboratoryGap import and the nine dependency-ordered module pins.
Entry point **85d25e7b867cc4ca78a2d8af8097076857492482**,
evidence **496a479e6dbd5d74a195f8dbf43980005d2cf654**.

I flagged the overly narrow comment on ray dependence. Commit
**279c178775a5ae0cf5711d649b936044098242ff**,
tree **085d00848653292103d575aeb1040bd3fdfc719a**, corrected that
comment and its pin. LaboratoryCircle **cc797228cdf78dbdaf1fcfa154f8d72cfcb89907**,
evidence **422586f4bd39cfa23f9433ddf1c3fd4b18bf1b26**. I verified
unchanged executable text and byte-identical direct logs.

I matched the original nine sources below to all 23 direct reports
with the [verifier](verify.py) **1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
The only reported axioms were propext, Classical.choice and Quot.sound.
I checked the eight unchanged direct imports, dependency closure and
absence of new rubric claims. The author handles the full trust-zero replay.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [DottedColumns](XuGap/DottedColumns.lean) | 8f97aa532732723235e9d619036c212ba01fb491 | 3f21aeba12f8aa993ac313b4b0e8d4d33d98665c043c0f4a7211a73d6f9fd1cf | 4 |
| [LaboratoryCircle](XuGap/LaboratoryCircle.lean) | 8cc94d7c6d63539b9f64df8c573847e70674a63e | 30ae623889dfde26aaf9714523cb6e427a249f4c8cb57b8b47d02b722035b47d | 2 |
| [LaboratoryGap](XuGap/LaboratoryGap.lean) | e7d3b5b722e3ec9fcd7e1c0c82fef8ebf7cbc4d9 | 4fae5472bffd944f2957a951c07a87410ac92ac9ce09ba17e8bdef9f83c22ce7 | 1 |
| [LaboratoryRay](XuGap/LaboratoryRay.lean) | 8239f576959120ced34558efa3452bfd07b86745 | 428f6a26895cc299d1d029876bffc1bfd6253a7bf549fa0dc492cd836e8093e4 | 1 |
| [ReferenceLine](XuGap/ReferenceLine.lean) | 31379e4927ebddaf815ec1586a28d8b5fe8888cd | fee44dbeb37ee43558061df6ac4a32ea2f2c2c89c417c98efbbd10a6abeead08 | 2 |
| [RotatedKernel](XuGap/RotatedKernel.lean) | ff52b5b0117abbbab75bee00d3efc5c4b1e2c8f3 | fdb1604d4a811a5807f2db6b5be1d1ea7eab5a812a003cf2e4273566c63f3203 | 5 |
| [ScalarFrame](XuGap/ScalarFrame.lean) | 565a7a801e9896f1a121109796732fafdc579836 | dd559e24b0995298fac69801e25678ec778e76738011ff609a5b930583d371ab | 3 |
| [SingleExpansion](XuGap/SingleExpansion.lean) | 31162a72cf660879f7adcd07876d2f36a9c76a50 | c4311da062704a71b0d88582db950d7abdcfdbf501147ba59139aba475f92e75 | 2 |
| [WilsonAxes](XuGap/WilsonAxes.lean) | 9f076b8652e7e412aa95720da65bc5b9eed97b56 | cedacff6ff307560791b3536b34f2cad530751d31c21dcb587a970f62dcdfb30 | 3 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [AxisField](XuGap/AxisField.lean) | 0a991d2e725ec4fb705783916570bc2a208316da |
| [CenteredSite](XuGap/CenteredSite.lean) | 4308eceb2e45bfe2c80d934f9cc4bb8dc0fde24b |
| [CircleInputs](XuGap/CircleInputs.lean) | 8cae7074d2e0d91c7a14a33c38acd38440f8dcd4 |
| [InwardCoherence](XuGap/InwardCoherence.lean) | 38616535137572787b0617b5609084dde88e3c08 |
| [LorentzCoreMap](XuGap/LorentzCoreMap.lean) | 19043ebf85bf3f91612d16788de032cd91e2e353 |
| [PhysicalGap](XuGap/PhysicalGap.lean) | 80760367a5d7da2e937abac7f2169bc5ce9de339 |
| [PointEvaluation](XuGap/PointEvaluation.lean) | c0456e64d48b2dd74a3032090e09d395f453f424 |
| [RayInputs](XuGap/RayInputs.lean) | f0ccc12d5b847a26ee1cd93ac1aa2a3d6ce19b5c |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 01:45:10 UTC.
