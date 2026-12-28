# The transverse frame and the common laboratory circle

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for 37 theorems in ten modules at
**6141176abd1bebee04bcddce593ae3b5b385c296**,
tree **d3c60f535520269b10912fd1096b873abe86bcfa**,
parent **9bfe8f2b441bf3542f4c5eae195ce113012c008f**.
No correction needed. H1 and U1 remain open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 701–713, 799–829, 860–876, 905–938, 976–998,
1009–1038, 1055–1059 and 1786–1801. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Rotation and duality

For the unit spinor $u$ and partner $u'=(-\bar u^1,\bar u^0)$,
$\det(u,u')=1$. Contraction with the lower momentum $k_\mu$
uses $u^{\mathsf T}(k_\mu\sigma^\mu)\bar u$. Thus the null ray is

$$
n(u)=(1,2\operatorname{Re}(u^1\bar u^0),-2\operatorname{Im}(u^1\bar u^0),
 |u^0|^2-|u^1|^2),\qquad n(u)+n(u')=(2,0,0,0).
$$

The inverse of the column lift sends $u,u'$ to the spin basis
$e_0,e_1$. Write $k'$ for the rotated momentum. By exact duality

$$
k'_0+k'_3=k_\mu n^\mu(u),\qquad
k'_0-k'_3=k_\mu n^\mu(u'),\qquad k'_0=k_0.
$$

Mass invariance now gives equality of spatial norms. Duality yields
a linear Euclidean isometry on momenta, hence the same rotation on
positions. A transverse spatial displacement rotates to a vector
with zeroth component zero and sum of zeroth and third components
zero. This puts it in the fixed plane.

## Longitudinal lift

At rapidity $\log(1/E)$ with $0<E\le1$, the spin matrix is
$D=\operatorname{diag}(\sqrt E,1/\sqrt E)$. For momentum $k$
in the rotated axes and its boosted value $k'$,

$$
D^{\mathsf T}(k'_\mu\sigma^\mu)\bar D=k_\mu\sigma^\mu,\qquad
k'_0+k'_3=(k_0+k_3)/E,\qquad
k'_0-k'_3=E(k_0-k_3),\qquad
k'_1\mp\mathrm i k'_2=k_1\mp\mathrm i k_2.
$$

This is forwardBoost. The inverse transpose on positions fixes the
transverse plane. The group product applies the same rotation at
every energy, then the longitudinal lift. At $E=1$ the longitudinal
factor is the group identity, so the entire lift is the rotation.
No regularity of the chosen section is proved.

The assumed chargeLaw on both basis charges extends by linearity to
all spinors. For the action $U$ of the product lift on the smooth core,

$$
\sqrt E\,Q_{e_0}U=UQ_u,\qquad Q_{e_0}U=E^{-1/2}UQ_u.
$$

SpinTurn.bar supplies the adjoint formula. The derived frame has
both aligned columns and a common reference displacement throughout
the allowed energy interval.

## Field and quantifiers

For the tensor map $R$ and point scalar $s$, the transverse line uses the same dotted partner
$\mathrm{spinPartner}(\bar u)$ and tensor $R(\mathrm{dottedQuartic}(u))$
in the moving primitive and the collision premise. For nonzero spatial
offset, `transverse_weight` gives MovingSite with $s$ and EvenWeight $2$
with $s-v\,\mathbf 1$, where $v$ is the scalar vacuum value.

For $w^0=0$ the offset in `laboratory` is the spatial part of $w/2$.
The gradient $K$, finite part $L$ and exponent $n$ for both Wilson
columns are fixed before the ray. For each transverse unit spinor
the supplied LaboratoryRay uses precisely SpinKinematics.frame from
the same charge law and unit proof as the derived line. RotationSlot
identifies the charge and translations. PointAxes supplies covariance
for this frame. The collision descent, shell, angular data, matching,
point axes and laboratory Wilson expansion remain inputs.

Other inputs include the continuum sector, chart, SpinKinematics with
full lifts and duality, SpinMultiplet covariance, reference curl,
quartic normalization, parities, CapLift, PointScalar, scalar invariance,
normalized identity and vacuum value. The circle construction does
not require $\|w\|=1$. The later gradient uses this condition for
nonzero separation. The gap theorem further requires $v\ne0$, all
unit spatial directions and the remaining stress and locality inputs.

## Frozen checks

I ran `git diff --check`, checked the import closure and matched the
direct reports using [verify.py](verify.py) **3f3b6fea244e41ae3c2e421423048e824e80b66d**.
Only propext, Classical.choice and Quot.sound occurred. Independent
symbolic tests of the spin pair, Pauli signs, rotated time, mass,
longitudinal duality, fixed plane and product columns gave 53 zero
residuals. The author handles the full trust-zero replay.
[Scope](README.md) **ed92ed3bee0704ae2972b99e60dd44592c013724**,
[rubric](rubric.tsv) **a36c5c6a2a384aa23063c272dc9dca9d57bed253**.
XuGap subtree **0459de6be9e6f16b509e3f4379f9e027a77a9510**.

| Direct predecessor | Git blob |
|---|---|
| [DottedColumns](XuGap/DottedColumns.lean) | 8f97aa532732723235e9d619036c212ba01fb491 |
| [LaboratoryGap](XuGap/LaboratoryGap.lean) | e7d3b5b722e3ec9fcd7e1c0c82fef8ebf7cbc4d9 |
| [MultipletLine](XuGap/MultipletLine.lean) | 23688937aabcd46bdf40f4eccc9882265950bfd8 |

Commit **37dc9eca1f7cb432af0f79ee003f1abc0051bc43**,
tree **da4220ae43db2ff440c994ee6876341e98269d7d**, added the
TransverseCircle import and ten ordered pins, and updated the
research index file count from 931 to 941.

| File | Proof blob | Integration blob |
|---|---|---|
| [XuGap.lean](XuGap.lean) | 6e02bf2b23c23e6c8e48dd2e7e2324534b99c048 | 64a36fc280efa8352da74374ded24db90762f4c8 |
| [evidence](evidence.json) | 22ba131f72d700d3900941adc8a00f9a2da9f1a5 | 695e04bde17a1f494bab9842da1e05d3e412839f |
| Research index | 471482f2bd2c87aa8719dd24e0c8b2ac6ed08e73 | 6eb409c741b86d19ab1d621cdcdf287dc3593a0f |

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [AxisIsometry](XuGap/AxisIsometry.lean) | c022fa470fc38b39d22e792e78787bb96c89dc00 | 3ee063a83001008dc7e15799d85cfa5fa23bb88c7e7f6ffdf7cb1605bf4ed6cc | 2 |
| [AxisLift](XuGap/AxisLift.lean) | d35b48eaa80ff5fa6bd331d3e0b02be390bc0510 | ae0a0312c0c98ba5cb56dcecc4005980685e34d4d4e922a5aa4c2f844209adb6 | 8 |
| [AxisPlane](XuGap/AxisPlane.lean) | 9aa7e716650dc8b7399b2a033368a476ce6943ba | 3e1695fcd201208bced53024e9cc5264169a0d882f09604f308fe0261257f9dc | 4 |
| [BoostColumns](XuGap/BoostColumns.lean) | 27a2f47e26b6136b9c1a44f1b53b3ace346b97dd | e351903ad823aca0adbcc0aa76527b8a374cc1153920f1dcef39137cc91e8247 | 5 |
| [BoostSymbol](XuGap/BoostSymbol.lean) | a7a888b978a782d6a1fcc018e76b5c164537b585 | 72916a80391cd1282c80dd66cf7075abbd5c048e49572fc763c2a90946b537c6 | 2 |
| [ChargeFrame](XuGap/ChargeFrame.lean) | 780b7f1442aaee50c81454745a909a0e2ff0f44b | dc51c3ffe6b5c05c52ca7ae8303c58d7dd8ede66901d0f0a7af1fa36a7da94ec | 6 |
| [FixedPlane](XuGap/FixedPlane.lean) | 83f49564066d332dbe8a9d3d26884ec27e1d17fc | fa1bf327bce4cbd76b8075b3139caebaa5c06d9ef4078ee24f3f22a5ee0654e8 | 3 |
| [RotationEnergy](XuGap/RotationEnergy.lean) | 10bf6cdb1daf287907bc3fc5e7e40bc995eb8210 | da783da8f39d64e22fe55528faf796dd619e8259d1cc1543ca892404213fe4a2 | 4 |
| [TransverseCircle](XuGap/TransverseCircle.lean) | 6dd24b6d596506077308333dce768e4249625f42 | 33bef5cfe540e13e57416bc08e039380fd69e0eea6dba39c819300d25ee0b1c4 | 1 |
| [TransverseLine](XuGap/TransverseLine.lean) | 1fccad8018e1de046002353325abc8d531d8a2f3 | de7ce518e4e1e3ad515954a0a2a3e007cc8fed7394af1bda7095954c9b8a236e | 2 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 02:52:37 UTC.
