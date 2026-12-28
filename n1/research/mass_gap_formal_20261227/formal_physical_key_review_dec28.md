# Review of the physical unit separation and key identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the seven additions at
**72a7c37849c4d44cd17ef3f4ae38effcd44eaf69**,
tree **79c8cc88926a51e4bc802c966ef3799e7122a3e7**,
parent **0a3847cf20bb657bb3c78a1f603a33fd07858865**.
**H1 remains open. No score change.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 799–815, 833–847, 860–955 and 1608–1702.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## Signs and domains

Fix external energy $c>0$ and sites $\pm rx$ with $x\ne0$ spatial.
Xu takes $x=w/2$ for unit axis $w$. For the current direction
$n=u\bar u$, the primitive uses $\bar u$. Lean's spinBandBar on
$\bar z$ uses coefficients $z$ for the dotted charge. Its variation
$q$ includes $e^{i\pi/4}$. The two phases in rayAct give
$\partial_n=i[P_n,\cdot]$ with band momentum $P_n$.

The uncentered pair $U_n$ uses scalar $S$ and current $a_n$.
With $t=-\log r$, the uncentered displacement primitives $V,Z'$
already include the factor $r$. On each finite interval $0\le t\le y$,

$$
 \frac{d}{dt}U_n(e^{-t})=-(\partial_n V(e^{-t})+qZ'(e^{-t})),
 \qquad
 U_n(1)=U_n(e^{-y})+
 \int_0^y\big(\partial_n V(e^{-t})+qZ'(e^{-t})\big)\,dt .
$$

The outer actions follow bounded restriction to the external band.
Write $+,-$ for the two sites and $a_x$ for the one-form along $x$.
The odd products in the second primitive occur in the order
$r(a_{x,+}a_{n,-}+a_{n,+}a_{x,-})$. The second plus sign accounts
for opposite velocity and graded order. No coincident product or
derivative in the full Wilson space enters this argument.

## Wilson input and fixed terms

The Wilson words require a common complete normed space, finite sums
with locally integrable coefficients and measurable locally integrable
remainders bounded eventually by $C e^{-\delta t}$ with $\delta>0$.
The physical matches for both primitives hold for every $t\ge0$.
The match for $U_n$ and the separate match of its local coefficient
sum to the Euclidean mean plus angular modes hold eventually.
One linear extension of the ordinary limit acts on coefficients
and their integrals. The integrated remainder retains its full
convergent integral.

CollisionDescent and AngularMotion supply the scalar relation,
rotation, spin, boost and tested descent inputs. Point matching,
identification of the two actions and physical even parity of
pointSum give the unit identity. The fixed_terms lemma uses angular
parity and stabilizer hypotheses for the abstract weight-two point
sum. It supplies no physical parity identification or locality and
boost estimates for the entire integrated primitive.

## Centering and endpoint

Even scalar smears on the smooth domain imply stationarity and dotted
closure by detection. Compact-test normalization and weak uniqueness
give the identity's compression $P_c$, the energy projection.
Thus for any complex $v$, the scalar $\sigma=S-v\mathbf1$ has the
same single-site descent with unchanged current and curl primitive.

Let $W_r$ be the centered pair and $N_r,M_r$ its gradient and exact
terms. With $K_w,Z_{w,n}$ the fixed primitives and $Y_>$ the higher
point part, MovingSite.key gives the right-hook identity

$$
 \begin{aligned}
 v\big(a_n(x)+a_n(-x)\big)
 &=\partial_n\left(K_w+\int_1^{1/c}N_r\,\frac{dr}{r}\right)
 +q\left(Z_{w,n}+\int_1^{1/c}M_r\,\frac{dr}{r}\right)\\
 &\quad+\partial_nY_>-W_{1/c}.
 \end{aligned}
$$

The outward integrals are oriented and vanish at $c=1$.
The primitive is linear in the dotted slot for fixed data.
Applications still need common data across rays and bands, geometry
and charge-frame matching, and the reflected identity. MovingSite.key
does not equate the centering unit with CollisionDescent.one or
establish $\xi=v^2\ne0$ for the collision constant $\xi$.
The Wilson realization, shell estimates and full-sector gap remain
outside this implication.

## Audit

The [entry point](XuGap.lean) **349300a9070a3b42db10f9134c91fbcb6c9d0d48**
and [evidence](evidence.json) **ebbf3cdeaf9d9e8aa67b9101a3b82ef152d539fc**
are unchanged at this input. I checked the diff, both predecessor pins,
forbidden constructs and 16 distinct reports with the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**. All reports list
propext, Classical.choice and Quot.sound. The author handles full
replay. Raw logs use each module basename with extension .log under
local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [CenteredSite](XuGap/CenteredSite.lean) | 4308eceb2e45bfe2c80d934f9cc4bb8dc0fde24b | 1c80b6c16302ba2f96aef5a285eb1d49c81aff36a8e4d7309958b47565574636 | 4 |
| [CollisionPoint](XuGap/CollisionPoint.lean) | 4c1608c0c02b48f7dbc436579d028d92e138ab00 | e8303aede97a92629101ba52c423fced26a3ea7f60f425f89d0b5a82ca99ba1d | 2 |
| [IdentitySmear](XuGap/IdentitySmear.lean) | 74f7a8ae2c7dc75c973ced82c9cf7fa40943c12f | 5c591f2546e781ada180174fc0012a8dddcc30d5b04fa63c4ad0bc6570efa6bc | 3 |
| [InwardBand](XuGap/InwardBand.lean) | 49b8a3973260fed24c265281ceb45f281ea68c09 | 0d954d051acb637458b7a88c1b062fc954082a92c4e95937c9329db523b85ddd | 2 |
| [PhysicalKey](XuGap/PhysicalKey.lean) | d1a00e4a98ac9f4c239593a54a9b8d3bd1c36a94 | 2cc18871a154fd7761af1b1233dda72247d0274a211b4d6a3c31c9f565c9ef21 | 1 |
| [UnitRead](XuGap/UnitRead.lean) | eadc705b2c43e533ef016629c304dcbc4d6d01aa | 9b7b12c79b3d074258cbc922aac89159596738f3c686eee079b32968c344a557 | 2 |
| [UnitWilson](XuGap/UnitWilson.lean) | 9e1382941d6eb970f49089c0fbb171501dd2b367 | c26a114726b30d561b026b18e67e30f85030853362ee5eea70f57f9e16b0e54d | 2 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [Initial](XuGap/Initial.lean) | 0ff97cf0d6883f3370d60377105aaabd46693239 |
| [PhysicalDisplacement](XuGap/PhysicalDisplacement.lean) | 1f5969cd1c5317fbc60768de38b5b0cc3dd8271d |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 00:45:57 UTC.
