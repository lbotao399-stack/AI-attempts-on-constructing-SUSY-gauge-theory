# Review of the unfiltered displacement and both circles

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the 15 additions at
**8e5d9dadceeb9fd603010b1b62653d7d28de3d35**,
tree **595913a0a8ca479afd0c4915c6813b5c178c99eb**,
parent **da1071560f2981dbcf2d42fff3dae8ecd60d3e51**.
**H1 remains open. No score change.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 799–815, 860–955, 1044–1066, 1608–1632 and 1686–1699.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## Two sites and one primitive per circle

For each energy $0<E\le1$, PairMotion requires one unfiltered MotionLimit,
including the endpoint limits and dominated limits of the gradient and
exact terms. The shell filter postcomposes both readings after the ordered
products. It commutes with $i[P_n,\cdot]$ for the momentum $P_n$
along the physical null direction $n$ on the band. The phased variation
$q$ on even operands also commutes with the filter when its charge
commutes with the cut and translations.

Write $r$ for separation, $s$ for relative transfer, $w$ for the site axis
and $c$ for the condensate. Let $a_n$ be the retained current, $W$ the
fluctuating pair, $B,Z,Y_>$ the unit gradient, even and higher-spin
primitives and $N_r,M_r$ the moving terms. The inherited displacement
identity and the assumed initial identity give

$$
 c\big(a_n(w/2)+a_n(-w/2)\big)
 =\partial_n\left(B+\int_1^{1/E}N_r\,\frac{dr}{r}\right)
 +q\left(Z+\int_1^{1/E}M_r\,\frac{dr}{r}\right)
 +\partial_nY_>-W_{1/E}.
$$

Both offsets stay fixed. The moving reading at energy $rE$ and transfer
$srE$ gives $r^4$ times the physical reading of $M_r$. The unit-band
endpoint at transfer $s$ gives $E^{-9/2}$ times that of $W_{1/E}$.
The primitive is complex linear in its spinor slot before the ray and
test are chosen. At $E=1$ both integrals vanish. UnfilteredRay supplies
the matching of the individual smears, the initial identity and both
endpoint shifts.

## Axes and charge

For a time-preserving isometry $J$, the position $Jx$ pairs with
frequency $k$ by $\langle k,Jx\rangle=\langle J^{-1}k,x\rangle$.
The boost axes compose on the right with $J$. The chart derivative
along $v$ therefore uses physical direction $Jv=n$.

For the normalized Lean chart spinor $z$, the primitive slot is
$\bar z$. The right dotted frame has columns $\bar z$ and
$(-z_1,z_0)$, of determinant $|z_0|^2+|z_1|^2=1$.
The second column gives rayBar applied to spinPartner of $z$.
Reflection reverses spatial component 2 and sends spinRay of $z$
to spinRay of $\bar z$. The reflected charge uses rayQ applied to
spinPartner of $\bar z$, with the same coefficients, offsets
$\pm Jw/2$ and condensate $\bar c$. The descent phase is $e^{i\pi/4}$.

## Point terms and remaining assumptions

Each odd summand of $Y_>$ can use its own boost axis. All derivatives
use the same $n$. For boost weight $j\ge3/2$ the shell factors satisfy

$$
 (sE)E^{j+1}s^{3/2}=E^{j+2}s^{5/2}\le E^{7/2}s^{5/2}.
$$

SpinPointField assumes odd parity, linear origin readings and the
pure-power transformation law with a fixed linear spinor map per
chart. The extremal weight is $(m+n)/2$ for degrees $m,n$.
DottedFrame.pointFields requires readings for every component $k$
of degrees $(0,2k+3)$ or $(2k+3,0)$. Finite support then gives
HighPoints for the higher part. Its identification with the ray's
$Y_>$ still needs evidence beyond the Casimir eigenvalues.

RayFields also needs the fixed and moving weight-two families and
the weight-$3/2$ endpoint boost. The moving and endpoint construction
uses uniform scaled words and local columns. With these inputs for
each normalized perpendicular ray and a shared CirclePrimitive,
each chirality separately yields CircleData for every relative range.
The reflected witnesses are independent inputs. No physical realization
or unconditional gap follows here.

## Audit

The [entry point](XuGap.lean) **3eb95001e9d3d9eb5ce6e17b67f84de768c066d9**
and [evidence](evidence.json) **93c9e670122029326cf2354200acab6565cb2172**
are unchanged at this input. I checked the diff, six direct predecessor
pins, forbidden constructs and 51 distinct theorem reports with the
[verifier](verify.py) **1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
The reports use only propext, Classical.choice and Quot.sound.
The author handles full replay. Raw logs use each module basename
with extension .log under local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [BoostReframe](XuGap/BoostReframe.lean) | 1e09731aad5b213f1b660ce6d71c6ec64f72e043 | f9ef37847dd70fa4af4e81ab2f063fc7e129e26011e0c633c974bfef4a371cd4 | 3 |
| [DottedPoints](XuGap/DottedPoints.lean) | c0fabbbb954c93a29f1415e942cc426fd3352473 | 323c1b408944b088a78264e9a410c45e9621d2b8981dfee608fd4b85c94fd0f2 | 2 |
| [EvenReframe](XuGap/EvenReframe.lean) | e3820ae9862c8bcf4df3a2e8aa540492bc4df04d | 46d10e3cbe1dbc7465b3f7778d84b313f33d8a1951ac5bcb552241bd2412269d | 5 |
| [FilterActions](XuGap/FilterActions.lean) | 4140a67b3634715d9111906bcf8534991af31964 | c15146e9f41eb795aa76628df236ac3cc5c9c232d93d9cfc0c1deede4c533787 | 5 |
| [GradientFilter](XuGap/GradientFilter.lean) | 53f8e8968a0d8f05fe1e4df26d4ecf1ac6f64e8f | 8bf9a69b80ac3c73c874738c4b332c2330b7e7c5dbb327e96cdea5213074e186 | 4 |
| [HighPointSpan](XuGap/HighPointSpan.lean) | df22ea8f1e12b19a8f9da14446eff2f13deb0ff2 | c70dff30437de4c8f604131300633434e16b04490439ea336d4e47d404b8c858 | 2 |
| [MotionFilter](XuGap/MotionFilter.lean) | 45fe9c425c9ceef126ab5bc264a4a6c108efe26a | 983c28cfa9b80982ae0a79b1ee9ebefc911235a5d4863033b56ade70c845ec51 | 3 |
| [PairMeasure](XuGap/PairMeasure.lean) | 22f7698aed0749629048e8d56d83d506cddf9b18 | f2f175424e472a6bd5f313d9a830ebf02eabad4d51d251ece04136d8bd3d6542 | 4 |
| [PhysicalPair](XuGap/PhysicalPair.lean) | 54ff060d2ba4f7fb6ed44981f80fa104266c295a | 034a5d3206b482c7f0c6ba5d9cf12d88954670e44703879a4936201946f28dbd | 3 |
| [RadialAxes](XuGap/RadialAxes.lean) | 405fabe5a2974b16a2af15319b141bec0c2ca44c | 5d36319f7e1206faa3497cc65c0a81783ffbb0a96557f661cd8a53b070b31e6c | 3 |
| [RayToCircle](XuGap/RayToCircle.lean) | 1fd9b492d210f1ad994cdb897527444ddbebb7e8 | 7ff96df584bd5e38b7024061662d251a55377fe4c1999d25c80a5d7919fcd95a | 1 |
| [SpinPointField](XuGap/SpinPointField.lean) | 7cfd2fbbb13c8da32db2b4756d3f9871b3567801 | 349ff662151031e26953246832d2a9fae0bda81c4b80b4433ca3b4eeb97b37ee | 4 |
| [UnfilteredCircle](XuGap/UnfilteredCircle.lean) | 08a58078d18114fe73ea30c1679a1e2af9778ca8 | 041392346780c4aa5811a04042fb5c85c2051a48cd9c9bff4209391747c8ddc4 | 4 |
| [UnitMeasure](XuGap/UnitMeasure.lean) | e4f3cd4fcdaef383a89af3f1691e8ed81d1eea59 | cfc5bace3a75de6a177e2830cef67368b4ce257199aa5cf8756f2631da9db7d4 | 3 |
| [WeylCircles](XuGap/WeylCircles.lean) | 361548413c6a3430fdc4cd37ba137102f1151d79 | 0211e4d6de153c0393acbd51f82ede56d67ae7360d097be83b6f2ad3fcd3d603 | 5 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [GapFromCircles](XuGap/GapFromCircles.lean) | eb14955e53b83e68fe068ff4ff4bb7e4c9b64332 |
| [Initial](XuGap/Initial.lean) | 0ff97cf0d6883f3370d60377105aaabd46693239 |
| [LocalRadial](XuGap/LocalRadial.lean) | 4820a5a76906fb3c6d93dd5cb8c58c7f0ed5ed65 |
| [MotionLimit](XuGap/MotionLimit.lean) | 95e2176342d5a72ceac43f1f744bd763c32fb394 |
| [RayGradient](XuGap/RayGradient.lean) | f0f571f9bb738fa70d6101ca60ec434fd653c3d1 |
| [SpinWeight](XuGap/SpinWeight.lean) | 0a57e533a83e5581ae5e1de1bb2d573def8242bf |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 23:48:27 UTC.
