# The exceptional tensor and the two-site radial weight

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for 52 theorems in 13 modules at
**06d5f09365623866370454430e5114ea68c01e9e**,
tree **c646d57420af67b13a8fecc02fe7b18fd7477b6c**,
parent **7a7fa66662b73ada042fb54178ef097a8e2059cc**.
No correction needed. H1 and U1 remain open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 701–713, 799–829, 905–938, 1009–1038, 1422–1447,
1610–1632 and 1786–1801. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Matching the field

For a unit spinor $u$ the partner $u'=(-\bar u^1,\bar u^0)$
gives $\det(u,u')=1$. SpinKinematics.full realizes these columns
by a lift $g$. For the field action and dotted tensor map $R$,
SpinMultiplet.base and quartic imply

$$
\mathrm{act}(g)B_*
=\mathrm{act}(g)R(\mathrm{dottedQuartic}(\mathrm{spinUnit}\ 0))
=R(\mathrm{dottedQuartic}(u)).
$$

This exact field supplies both the curl and the energy estimate
for the laboratory primitive. The reference frame uses the same
map evaluated at its own spinor. The reference smeared curl
remains an input. Its coefficient cancels by
$(-1/(2c_X))(-2c_X)=1$ for anomaly coefficient $c_X\ne0$.
Point covariance, both charge intertwiners and the mixed bracket
give derivative covariance. OriginBar keeps $e^{\mathrm i\pi/4}$
outside the difference of matrix elements, with the adjoint charge
acting on the bra.

## Signs and powers

For a test spinor $x$ and bispinor entries $D_{ij}$, the null
component $-2\operatorname{Im}(x^1\bar x^0)$ pairs with
$\mathrm i(D_{01}-D_{10})/2$. The off-diagonal coefficients are
$x^0\bar x^1,x^1\bar x^0$ in that order. The coefficients of the
exceptional field and mixedReading in the null displacement are

$$
\overline{\det(x,u')}\det(u,x),\qquad \overline{\det(u,x)} .
$$

For the boost spin matrix $M$, reference spinor $v$ with partner $v'$ and
$c=\sqrt E$ with $0<E\le1$, alignment gives
$Mu=cv$ and $Mu'=c^{-1}v'$. Consequently

$$
\det(Mx,v')=c\det(x,u'),\qquad
\det(u,x)=c\det(v,Mx).
$$

The first coefficient is invariant. The quartic contributes $c^4$.
The second coefficient contributes $c$ and the mixed field $c^3$.
Real null spanning extends the common $c^4$ to every displacement.
Exact position duality follows by testing translation phases at
every real multiple, removing any phase ambiguity.

## Radial conclusion and premises

SpinMultiplet.radial gives MovingSite for the original scalar
and EvenWeight $2$ for the rescaled two-site field built with the
centered scalar.
The component boost weights are $0,3/2,1/2,2$ in scalar,
current, displacement and primitive order. The corresponding
energy powers are $2,5/2,5/2,3$. Thus every ordered pair has
weight $2$ and total power $5$. At radius $r$ the logarithmic
displacement supplies $r$, giving $r\,r^{-5}=r^{-4}$.
EvenWeight controls both inner variations of weight $5/2$.

Inputs include the sector, chart, SpinKinematics and SpinMultiplet
with parity and covariance, CapLift, PointScalar, scalar parity and
invariance, ScalarIdentity, normalized compact smears and the vacuum
value. The low powers use first-column frames for all unit spinors.
The line also requires a SpinFrame with the charge law, both aligned
columns and a fixed reference image of the nonzero spatial offset
for every boost. Constructing these data and the collision inputs
remains separate from this theorem.

## Frozen checks

I ran `git diff --check` and matched all direct reports with
[verify.py](verify.py) **3f3b6fea244e41ae3c2e421423048e824e80b66d**.
Only propext, Classical.choice and Quot.sound occurred. Fourteen
independent symbolic checks of the Pauli contraction, determinant
signs and scaling gave zero residuals. The author handles the full
trust-zero replay. [Scope](README.md) **ed92ed3bee0704ae2972b99e60dd44592c013724**,
[rubric](rubric.tsv) **a36c5c6a2a384aa23063c272dc9dca9d57bed253**.
XuGap subtree **2396a47298e5de93d3a498a31133d1491a1d5ac2**.
Sole direct predecessor [ScalarPower](XuGap/ScalarPower.lean)
**d191910a5829ed8ed0e558922711b78f364753ca**.

Commit **830824ba59c8fde375eaa12a7725ec1a1c1e85c4**,
tree **df12e8c640912d7f1b4443713f178b8d25968de3**, added the MultipletLine
import and thirteen ordered pins, and updated the research index
count from 917 to 930.

| File | Proof blob | Integration blob |
|---|---|---|
| [XuGap.lean](XuGap.lean) | c07c82fbffb18a6d161012d3f587e795d2b1921a | 6e02bf2b23c23e6c8e48dd2e7e2324534b99c048 |
| [evidence](evidence.json) | e741d5e7c09b45df15f0d3f8cd108024de87844f | 22ba131f72d700d3900941adc8a00f9a2da9f1a5 |

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [ComponentWeights](XuGap/ComponentWeights.lean) | 35f820040c916113d8d726b268b3c3334952efd9 | 2b23a595c7b6bceb1ad36696c847f2c839e68bfdf1171e52cc0c7c9150b09594 | 5 |
| [DottedQuartic](XuGap/DottedQuartic.lean) | a7a4b33cb9ec44ddec83f1e7c472e2a7f8baa825 | 57b10dd83dc0b82f3ff93ec84cb8aa32c9aeee404c287faed77684cc9a605713 | 4 |
| [MixedReading](XuGap/MixedReading.lean) | 250a0ecb6cff0014f3fb4115399330f37907fb69 | cb111c59f190f22669f93c79c88cab8029e4a8aee69bfa9d0caf23557e1adc8b | 3 |
| [MultipletLine](XuGap/MultipletLine.lean) | 23688937aabcd46bdf40f4eccc9882265950bfd8 | b2a246abe070e827d05edea9280e1dcbd41bbace82f4c011a4fb4d798da40cec | 1 |
| [NullReading](XuGap/NullReading.lean) | 72973a1eeeaef91b1d1f9b72b511f335a5bc650e | 738ea1ba8597877e213219fa99f69d5a887df2433517869f4975800e5f3ba416 | 4 |
| [OriginBar](XuGap/OriginBar.lean) | 12898c6b28edf32ce5af1fc85ef3fc25e2a71e54 | d76fa76151b9ca2bf3fb0611813c6e183649ce13b59a0467e607611597c1f184 | 4 |
| [PhysicalQuartic](XuGap/PhysicalQuartic.lean) | d6a9db558de40b195160ce224aa7a7db493a311c | 6ee1c6bdea2dfbf048ee4dca584c9abe242bb8d78688a06ac5c10d44cfcf654b | 5 |
| [PrimitiveRay](XuGap/PrimitiveRay.lean) | 17b1be68e4cd1fd386776a3575fab07b70d0bf32 | 1cb3e2a9d268ff313a69d40bb1bca21aaa7013050170bcc137cfd75bc8202ccf | 5 |
| [PrimitiveWeight](XuGap/PrimitiveWeight.lean) | 798f5354b45b884ace598baef39bfb28d448e398 | b64e83c8fe091b0cf69f601a54dc94acd85e23a59eec80c799811a8f31c888d1 | 2 |
| [QuarticPower](XuGap/QuarticPower.lean) | 5abdcce1d5f64e768a587c937cdfc409847165b8 | ea1096f80f29cf71f7e93fabcb62b4f08a5e4a069e720d7faff08190429a526a | 3 |
| [SpinMultiplet](XuGap/SpinMultiplet.lean) | 13f21c8f4309217c42ec0d0f789152e70a677353 | 33e162520233bf16b00ba630f57c3789d00c6803719bfccca0090827943036e3 | 5 |
| [SpinPosition](XuGap/SpinPosition.lean) | da27967b01a66a928fd11194fba424d86c02d3a8 | a5eb0a8b2cec8301aaf6a0789a1a9aff0b2ae0f0d204b683d60de0eaad52ad4f | 4 |
| [VectorMotion](XuGap/VectorMotion.lean) | 1bad9b1fc4103225785ea54b81b517525f5fe3ec | ea26b312ab2bba5cc76635c8008d39b494a61f01554428a9e269d5dff1a6c4f7 | 7 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 02:39:26 UTC.
