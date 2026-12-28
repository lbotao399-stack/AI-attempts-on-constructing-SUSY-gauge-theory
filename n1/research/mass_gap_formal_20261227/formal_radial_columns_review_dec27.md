# Review of the radial integral and far endpoint

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the 15 additions at
**aa780462fdcc32ef5c3f1857fd7750ae28c99d82**,
tree **ea23b6d1627226fbe78cca122c9bacfd58ad36bd**,
parent **df33af2b21b23f36bf1e86ec2e101368e611db4e**.
No objection to the conditional estimates. **H1 remains open.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 906–955, 960–1066, 1608–1632, 1742–1801 and 1839–1846.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## Locality on a common input

RegionWord exchanges compact words with the product of the graded
signs. The formal adjoint reverses their order. Let $x,y$ denote
paired direct and adjoint outputs on a common smooth input.
RegionPair tests $\langle u,x\rangle+\langle y,w\rangle$ against
all $u,w$ annihilating the local word pairs. Scaling by $c$ acts
as $(cx,\bar c y)$. For odd pairs in spacelike separated regions,
first hold the second word fixed and then hold the first limiting
pair fixed. For second outputs $x',y'$ the result is

$$
 \langle x,x'\rangle+\langle y',y\rangle=0.
$$

This uses separate weak closure. It assumes no joint weak continuity
of the inner product. LocalColumns requires paired localization of
the full time-smoothed outputs on every low-energy input and of the
rotated vacuum outputs for every rotation lift. Those memberships
are hypotheses. For separation unit $r\ge1$, the localization balls
have radius $4r$ and the locality test uses distance greater than
$24r$. The output projection enters after locality.

## Integrated estimate

Write $t=\log r$, $e=1/r$ and $E$ for physical energy. The scaled
energy is $rE$. In integrated_pair and far_pair the Lean parameter
called $r$ bounds the relative transfer $s$, independently of
Xu's separation $r$. Joint characters separate momenta, so the
same Lorentz action works in the scaled spectrum. The energy and
strict timelike projections there at $rE$ equal the original ones
at $E$. The shell translation rescales by $r$, leaving the physical
transfer $sE$. The two charges scale by $\sqrt r$, their mixed
anticommutator by $r$, and their norms are at most $2\sqrt{rE}$.

For a normalized spinor $u$ and a compact transfer test $\chi$ away
from zero pairing with its null ray, integrated_pair needs the
following data on the continuum sector.

- The lift group is locally compact and second countable with
  continuous group operations and continuous momentum action.
- For every $0<E\le1$, the raw bounded-operator family $M(E,t)$
  is interval integrable in norm from zero to $\log E^{-1}$.
- For every $t>0$, both scaled variations of the same even word
  $r^4 M(E,t)$ at scaled energy $rE$ have OddWord witnesses of
  weight $5/2$. The degree $m$, growth coefficient $C$ and time
  bump $f$ of outer radius at most $1/4$ are common to both
  variations and all radii.
  Each witness requires polynomial column growth, LocalColumns
  and the unfiltered boost law for every $0<rE\le1$
  with one fixed unit-band target at that radius. The adapted
  boost and spatial axes may vary with the scaled energy.

For a uniform shell constant $K$, the even weight two gives

$$
 r^{-4}K(rE)^3\sqrt{s}=K E^3 e^{-t}\sqrt{s},\qquad
 \int_0^{\log E^{-1}} K E^3 e^{-t}\sqrt{s}\,dt
 =K E^3\sqrt{s}(1-E).
$$

The bounded linear filter commutes with the interval integral.
For fixed admissible $s>0$, after division by $E^3$ the timelike
vacuum norm tends to zero at each fixed $t>0$. Extending by zero
outside the integration interval gives the integrable majorant
$K\|\Omega\|\sqrt{s}e^{-t}$ for vacuum $\Omega$. No uniform strict
limit in $t$ is needed. At $E=1$ the interval has length zero.

## Endpoint and scope

Given a TransferPatch, far_pair requires uniform growth data and
a single short bump across all endpoint energies $0<E\le1$.
Its LocalColumns hypothesis includes rotated vacuum localization
even though the unit-band estimate uses only input localization.
If $P_E$ is the energy projection, the required zeroth column is

$$
 Y(0)=P_E\big(E^{-9/2}W(E)\big)P_E .
$$

Here $W(E)$ denotes the raw endpoint at separation $1/E$. The
identity lift at scaled energy one suffices for any weight.
The resulting filtered bound is
$C'E^{9/2}s^{3/2}$ with $C'$ independent of $E,s$. It requires
neither a nontrivial boost law nor a strict endpoint limit.

Application to Xu still requires identifying $M,W$ with the
subtracted separated products and realizing the hypotheses above.
The powers $r^4$ and $E^{-9/2}$ enter the required input data.
RegionPair alone supplies neither that growth nor the physical
covariance fixing the site offsets. These estimates do not construct
the circle families.

## Evidence

The import closure of LocalRadial contains all 15 additions.
The [entry point](XuGap.lean) **17a7429d4ba5a8bbb52a78e35dcfd0c19cd39621**
and [evidence](evidence.json) **48b6b8db0c4ffba795b9da7ab822fa55e5edae50**
are unchanged at this proof input. I checked the source diff,
the eight unchanged direct predecessors by pin, forbidden constructs
and 60 distinct theorem reports with the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**. Only propext,
Classical.choice and Quot.sound occur in those reports.
The author handles the full replay. Log hashes cover each raw
module basename with extension .log under local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [LocalBoost](XuGap/LocalBoost.lean) | c53dc98b919546a66a8158b4b22f1dd1e48fce71 | 5860123369059e517d4c6c49592067358d9a75d3545efcd88672d87389e43200 | 4 |
| [LocalColumns](XuGap/LocalColumns.lean) | cbeb59609cea05efb963ffae223e5423daf69757 | 2cac3c19534973fcb50728dac4090d06e966c606b8b0626e26332f62216fb51c | 2 |
| [LocalEndpoint](XuGap/LocalEndpoint.lean) | 06b1211795e8c9c954c94fbae6c153073ce76f0e | 99a7601ee311914b9b3a5bbe6a3c3174d43e31389724a783c07d55d91deada65 | 3 |
| [LocalEvenFamily](XuGap/LocalEvenFamily.lean) | d8ec65171b5860b682f3319b52070cb13b6c1473 | 38919f349e24314eadd77bdff4563f8b9d5b53901d1998916a43e299c54ad67b | 1 |
| [LocalOddFamily](XuGap/LocalOddFamily.lean) | 1508eb1a4c6b248d87502b7d5bdac3ff3899c5e1 | 1bf14fa6b215e62f4a7b6e918182586cb012f62106047aeb4a03aae87b34e2ee | 3 |
| [LocalOddFrame](XuGap/LocalOddFrame.lean) | ed2ec4f230f8093456215204519574ad78138bd0 | 32680b9948d5abef6f7d437b226de9eef3147140ea1751e51f09386ddfaec3af | 3 |
| [LocalOddInterior](XuGap/LocalOddInterior.lean) | 83d6478807be8664ca9a19ca80278bcfce0a641a | 2f146fc476ff5df4595bdde20c0ac1bdf91434a3a8b2febfb8889d983f6e6e35 | 3 |
| [LocalRadial](XuGap/LocalRadial.lean) | 4820a5a76906fb3c6d93dd5cb8c58c7f0ed5ed65 | 930cf638ac86428b0ae89058f142e131cdef027b48e05ef439f3f7fe868202d5 | 3 |
| [RadialRead](XuGap/RadialRead.lean) | 3a20362b1de195cbfcedb8ec2f5c07ce6dacf6cc | b047196c41cb2cb6e99150af253c17e4b71a6f3a2d756e6a3ef2346c0d43f7ee | 5 |
| [RegionPair](XuGap/RegionPair.lean) | d6a6fbb49214756838defc29f6f8bd2bfb00c6c8 | 6180dc20e0a5a650c761509c5291ef12c32a56c871fd4559da9463882a4bd4bb | 6 |
| [RegionWords](XuGap/RegionWords.lean) | 676e47070edfb1036ada433e3e776e0107e9a10b | 3e59261bf90cee3192338f107bafa40f24696489a437608fda9e5582ac3de2d2 | 6 |
| [ScaledInterior](XuGap/ScaledInterior.lean) | b7a75952e63e7c1bcab63c9fd205b6ae5ebb4103 | 5b7549af91615ca3d32aa655f5f09d87da63acccd6254e1d484be55968884775 | 6 |
| [ScaledLorentz](XuGap/ScaledLorentz.lean) | 3da5222840f396a586abb46942c1eff6bc0d4840 | 0347d24c5afe30e600a402e4fa75c442b4ff834c3157121323bb3494bf497e9a | 6 |
| [ScaledPolar](XuGap/ScaledPolar.lean) | 913e325941627f161d59f3660582dcc5f15f9023 | fcdf741ce7a96389a3811a677d870d33efd3a1965a5fc0568745dad3941f8962 | 5 |
| [ScaledVariation](XuGap/ScaledVariation.lean) | 1424f983b26da8cbe48f94f0080e9c938b06aedd | f512b20313fe082e5a2961bb7d11bdc8e05b590260bf1294a76760fe790b5ec0 | 4 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [BoostPull](XuGap/BoostPull.lean) | 6d05bc0e20c1efe1612a9f3fec24f0336351d35f |
| [CircleMotion](XuGap/CircleMotion.lean) | ebe95ee522ba5dca2429b6f73b0c54ae8700f601 |
| [OddClock](XuGap/OddClock.lean) | a0c92d4569cd4eeec8c896c0d5976f4a98d863b7 |
| [OddLocalPair](XuGap/OddLocalPair.lean) | 64d1e7a0767e51fa7516f398a022a452b3cd4a01 |
| [PhysicalEvenFamily](XuGap/PhysicalEvenFamily.lean) | 4ddc206b930efbf0c18f54103d6cde7bfa5ebe08 |
| [PhysicalInterior](XuGap/PhysicalInterior.lean) | aaa05b5a6a5856fe83257a97f7bd029706970233 |
| [PolarVariation](XuGap/PolarVariation.lean) | 2cac8bf21c478a1909e8a5e4cdbf453166d4ba9f |
| [TimeWord](XuGap/TimeWord.lean) | 0cb5122dc73d0c4c7de5337aed4f8598378e9994 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 23:17:43 UTC.
