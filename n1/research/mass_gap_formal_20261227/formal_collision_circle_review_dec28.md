# Review of the collision estimate on a physical circle

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the 22 additions at
**51c707b788e1e785c81f5dadf2b29691e159c8e1**,
tree **640fe4800c729c5b67447a7a93603ef8b30dce1e**,
parent **7a1ef79f301eba7c61c4f12e2c9eedc83607ec48**.
**H1 remains open. No score change.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 905–955, 960–1066, 1608–1702, 1711–1767 and 1820–1847.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## The inward word in both frames

For half displacement $x\ne0$ and radius $r=e^{-t}$, $t\ge0$,
the sites are $\pm rx$. Write $S,a,d,b$ for the uncentered scalar,
current, one-form along $x$ and curl primitive. The ordered inward
word has weight two in every term,

$$
 M(t)=r\big(b_+S_- -S_+b_- +d_+a_- +a_+d_-\big),
 \qquad 2+0=0+2=\tfrac12+\tfrac32=\tfrac32+\tfrac12.
$$

The point laws and the image of the separation are InwardFrame
inputs. They imply the pair laws. At energy parameter one the rapidity
is zero and the energy coordinate stays fixed. Its implementer $W$ commutes with each cut
$P_c$. The inverse leg $W^{-1}P_c$ is contractive. For a bounded
reading $X$, the rotated reading is

$$
 (W^{-1}P_c)^\dagger X(W^{-1}P_c)=P_c W X W^{-1} P_c.
$$

Coherence of the target at positive cuts removes the extra projections.
Thus axesCut applied to the same Wilson word recovers the reference
pair at each $t$. Testing the two cuts on finite-energy vectors and
taking the common finite part gives covariance of the integrated
word for every boost. The rotation requires no second expansion of
this word. The point sum has its own assumed weight-two law.

## Locality of both inner variations

The integrated finite part belongs to the closed span of actual
positive-radius words. The approximating combinations have norm at
most the norm of that finite part plus one. For integer cuts
$c=1+j$, $j\ge0$, write $Kc^m$ for the polynomial cut bound.
For each input $v$ and either normalized charge $Q_c$,

$$
 \|[Q_c,\mathrm{cut}_c(v)]\|
 \le 4\sqrt c\,Kc^m\|v\|\le4Kc^{m+1}\|v\|.
$$

The same estimate holds after the axes change and the descent phase.
The column limit uses this common bound on whole combinations.
A scalar coefficient multiplies the direct column and its conjugate
multiplies the adjoint column on the same input. Both pass to the
local closure with the fixed short time smear. The lab radius is
$1+\|x\|+1/8$, with the corresponding rotated radius in the other
frame. This proves the paired column locality needed for the two
odd variations. It requires no bound uniform in $t$ on the separate
Wilson coefficients.

## Quantifiers and estimate

UnitGradient.collision_circle chooses the linear primitive
C.outside of K.onBands before any normalized transverse spinor $u$
or compact test. The shared data include the angular space, K.N,
K.ray, the finite part, cut maps, displacement and centered scalar.
The primitive is evaluated at $\bar u$. CollisionRay permits
ray-dependent collision mean words, angular witnesses, $U,M$,
charge and frames. The test support must avoid zero pairing with
the retained direction.

For external energy $0<E\le1$ and relative transfer $s>0$ in a
fixed bounded range, the fixed term and integrated moving term
both have shell powers $(3,1/2)$ in $(E,s)$. The radial factor is

$$
 \int_1^{1/E}r^{-4}(rE)^3\sqrt s\,\frac{dr}{r}
 = E^3\sqrt s\,(1-E).
$$

The outer charge adds $1/2$ to the energy exponent. The high-spin
derivative has powers $(7/2,5/2)$. The far endpoint uses the extra
energy power in $(9/2,3/2)$ to give the strict bound at $7/2$.
The resulting right-current RootedGradient has powers $(7/2,1/2)$
and the strict timelike vacuum limit for each fixed positive $s$.
Constants may depend on the ray and test.

The proof assumes the common linear Wilson family, the per-ray
Wilson words and their physical matches, physical parity,
single-site descent, collision and rotation inputs, high-spin readings,
cap lift and both frames. LineFrame includes low-energy powers
$2,5/2,5/2,3$ for the centered factors in each frame. The charge
normalization alone imposes no determinant-one complementarity.
Nonzero condensate, root inversion, the reflected family and the
full-sector gap remain outside this result.

## Audit

The [entry point](XuGap.lean) **151ed7cbcd96631ef171fd86562d6363d38f0c2e**
and [evidence](evidence.json) **b798776b97fe28a3369cedb9d75221e4a5059bd4**
are unchanged at this input. I checked the diff, ten direct predecessor
pins, forbidden constructs and 60 distinct reports with the
[verifier](verify.py) **1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
The reports use only propext, Classical.choice and Quot.sound.
The author handles full replay. Log hashes cover each raw module
basename with extension .log under local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [AxisCut](XuGap/AxisCut.lean) | 4cd4e1cd5e022adf0fa5360ca02c7a9f07b129d6 | cae5ce5c502e14adcdf94bd69162c9a430b405d6ddaabd149ae4213c47f8f42d | 8 |
| [AxisField](XuGap/AxisField.lean) | 0a991d2e725ec4fb705783916570bc2a208316da | b89ffac1a693948e4df81ee3449f11c4bd2ba7ab3f7c322e242ef529da2c125b | 2 |
| [ChartErrors](XuGap/ChartErrors.lean) | d63a2de45f8f4a2b6323e8d9edfb7cbd3c3f46f0 | c03979ac29c496ecec8de384958766a045437a91aa425f8e7524fd005b7aa76e | 1 |
| [ChartGradient](XuGap/ChartGradient.lean) | 066ab4dac26304de570db8156eccb90b47b4dcba | e016e78c33226e6e49c950d2c6ae7f8bf20a2ebce0edeeff915c773deab70d8b | 1 |
| [CollisionCircle](XuGap/CollisionCircle.lean) | 48bd4fcd92e7e1618912ac963d23c75b57ea3a24 | 2443a8364d208de1304235ff71ae6956f2cfd337e563bd521514c2e302376cbd | 1 |
| [CollisionRay](XuGap/CollisionRay.lean) | cfb902932d24187a42439fa2af89d6fc428f3c8b | d0da96b585542e377e5fd97258110cb82b67b37c38010d55aef3d8305632be0e | 1 |
| [CutTurn](XuGap/CutTurn.lean) | 20b4b937f11eb39395579f0c5451ad3817ceb242 | 7e7dc6714a9e5d8210845fcf3484cbf1eec9aa062d8b2a8c515eddb29bf7a5b3 | 1 |
| [FixedCollision](XuGap/FixedCollision.lean) | 8a072cb1e173803d6ca01ba184a78ed719775132 | 9f68e5cd442544c0fc1c962e57c8eebc27f38fb5b7e6229786e3eb793644da15 | 1 |
| [FixedRead](XuGap/FixedRead.lean) | 79410ce689fe5782167fef55235b8eb05dd6c679 | 3752d023cd8dbf0a2c42998ed71aa1ce17fb87260e50ce579005db8ff261eb80 | 1 |
| [FixedShell](XuGap/FixedShell.lean) | 8f4e4635619ce5971ac0d7ce67f4c9d7240ac900 | 593922b68fa147cf741b19fa883ddefe553489e034fece326299f7d3bee14847 | 2 |
| [InwardCoherence](XuGap/InwardCoherence.lean) | 38616535137572787b0617b5609084dde88e3c08 | c05a57b1958f058bb75e1e05bee3d31e7b736b5148d5842d8b33091adad523a2 | 2 |
| [InwardFrame](XuGap/InwardFrame.lean) | c2550876bfcc9f3e30a888515eb4f8a608d642dd | f19f669a4f6a7c3bfd9e98f499690c2ed1c71d0fea62e0b68ecfda3688eb8d03 | 3 |
| [InwardLocal](XuGap/InwardLocal.lean) | b2fb311a99920e40926a25322d39b2fce5ec7e25 | 6e1f8f464d37e92b0103c587e0ba24e359392314de74eba3ae9ee661213b983d | 4 |
| [InwardTurn](XuGap/InwardTurn.lean) | 135d16d6e3d410e4a3f3521800ef266059b0e4bb | 4f6ec5469b1cceaef8dbb962ec01eb33c07e2e918e3589dece21b6f876f0b390 | 3 |
| [PhysicalHigh](XuGap/PhysicalHigh.lean) | 04f29d665031e14494fe0b042593325b20a45d73 | 861b8706b4b76ef31890b0e8414e9e25d8bd4d2abc78f7267c968ca507f49ae9 | 3 |
| [ReadSupport](XuGap/ReadSupport.lean) | dcce397c50b1ecd7ae9498e08efbcfa475837d42 | 29541dcd8ffe0bc88d4a618a41e5fcad91172cd3934ce3080174139c63832a22 | 5 |
| [ShortClosure](XuGap/ShortClosure.lean) | cb5d168501c0ee09100f1253c1e9613ebed99b7e | c62dc723ee41d97b9c21b97bd90fe0f9a9b216d05d8f46dc43624c410e8b8a6b | 4 |
| [ShortLinear](XuGap/ShortLinear.lean) | 6323414cfe5884a853352dc4ebbf701f9d1be76c | 791be770dd5048319038dcad15cc18dc5dd714a214cbc7e56473c9c0ca3a81ee | 3 |
| [ShortLocal](XuGap/ShortLocal.lean) | 66620ff874a1c03e2780e0b9105336982dc8a8ab | a5f7ab02f6872b2550f291a2138ddda0a4ff13d07286270a229172d0ad1841bd | 4 |
| [UnitSupport](XuGap/UnitSupport.lean) | 0deecb19fbafee5c3a2bebc6564608707a0aea66 | 0a9e9b74a122c3a399a2cce1aa5a2d2f566b6604c15d3389010305c6a02c6207 | 3 |
| [WilsonCharges](XuGap/WilsonCharges.lean) | cc9a09b94f532bd9db36d2315d3eaf3d7e48b383 | 46bf538300dd036dc513794d438004362d4b5d23d21c0de0636efc0a47acb5db | 4 |
| [WilsonSupport](XuGap/WilsonSupport.lean) | 37195853fccab6e5d912aa945be13d671ae569fa | e71b886cba9d64f530329cd74c3c9872bcb81e0da15700a0f637f2f0b673cdf2 | 3 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [DottedPoints](XuGap/DottedPoints.lean) | c0fabbbb954c93a29f1415e942cc426fd3352473 |
| [InnerRadial](XuGap/InnerRadial.lean) | 6186de7169c2de743fc7cb149bbd6a083d03597f |
| [LineFrame](XuGap/LineFrame.lean) | 2f023c8bff062b6e426c26e883040c86041c4cbf |
| [MeasuredMotion](XuGap/MeasuredMotion.lean) | fda3018bedfe31819f47d1cb3196ba171db2be79 |
| [PhysicalKey](XuGap/PhysicalKey.lean) | d1a00e4a98ac9f4c239593a54a9b8d3bd1c36a94 |
| [SpinColumnPair](XuGap/SpinColumnPair.lean) | 1cfd0fa075194bc99d6b24036de71497d45dc9c1 |
| [SpinFrame](XuGap/SpinFrame.lean) | e7e6fe31fc4e876446aaa438920828bbd0f4be35 |
| [UnitTurn](XuGap/UnitTurn.lean) | 8974e0276fb60ce88dc392f9b8d6b2a4290b685a |
| [WeightedPair](XuGap/WeightedPair.lean) | 129d4c5dfccb2a39a28f879e3ead665cac05a76e |
| [WilsonClosure](XuGap/WilsonClosure.lean) | e1e2207385a2c3b64b31464a1d00ef5471599bb1 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 01:19:07 UTC.
