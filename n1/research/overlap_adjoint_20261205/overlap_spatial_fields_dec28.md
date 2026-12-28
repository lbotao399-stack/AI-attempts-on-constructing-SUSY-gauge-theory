# From separated odd products to the spatial initial identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input `d9eaf500c8cdff96ae92bba46204113dec8a7a04`.
Proof `c4154b6d871eb11b810765f4c2e4caa4405b163f`.
[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), source SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
lines 799–815, 889–949 and 1610–1696.

## Two derivatives and a fixed positive time interval

Keep the multiplet and conventions of the
[angular calculation](overlap_angular_fields_dec28.md).
At the two ordered sites let $S$ denote the chiral scalar,
$A=a_n$ and $T=a_d$ its odd descendants in the null and displacement
directions, and $B=b_{dn}$ the even primitive. Suppress the outer
multipliers. The middle multiplier $U$ commutes with the charges and
translations. For the rotated odd action $q$ write $D=\partial_d$ and
$P=\partial_n$. The normalized relations
$qS=0$, $qA=PS$, $qT=DS$, $qB=DA-PT$ give

$$
\begin{aligned}
 q(TUA+AUT)&=(DS)UA-TU(PS)+(PS)UT-AU(DS),\\
 q(BUS-SUB)&=(DA-PT)US-SU(DA-PT),\\
 P(TUS-SUT)&=(PT)US+TU(PS)-(PS)UT-SU(PT),\\
 P(TUS-SUT)+q(BUS-SUB+TUA+AUT)
   &=(DA)US-SU(DA)+(DS)UA-AU(DS).
\end{aligned}
$$

[OrderedDisplacement](FieldMatch/OrderedDisplacement.lean) keeps the
order of both odd products. For radius $r=\exp(-t)$ and an upper
unit direction $w=(w_0,\mathbf w)$, the ordered argument is
$(rw_0,-r\mathbf w)$. The multiplier derivative on an arc has
two outer terms and one middle term with relative factors $1,1,-2$.
[EuclideanDifferential](FieldMatch/EuclideanDifferential.lean) passes
to the middle limit before integration. On a fixed compact arc at
strictly positive time, each differentiated tail is summable by
[CrossUniform](FieldMatch/CrossUniform.lean).
[ArcIntegral](FieldMatch/ArcIntegral.lean) integrates the identity
on that arc. There is no uniformity assertion as the arc reaches time zero.

## From arc differences to one spatial direction

[AngularModes](FieldMatch/AngularModes.lean) uses a finite-dimensional
continuous evaluation on the sphere. Assume it spans, is even under
antipodal reflection and has mean zero. A functional killing all upper
arc differences gives a constant on the upper hemisphere. Evenness and
continuity give the same constant everywhere. Its mean is zero. Thus
the differences span, including the values at the equator.
[AngularSampling](FieldMatch/AngularSampling.lean) uses one linear
section for both primitives. [ArcMotion](FieldMatch/ArcMotion.lean)
then derives displacement of the descendant, which was an input to
[AngularGap](FieldMatch/AngularGap.lean).

[PolarModes](FieldMatch/PolarModes.lean) requires that, after spatial
reflection and removal of the constant, the two polar coefficient rows
eventually have the same finite mode space. The positive-time expansions
and the spatial expansion use the same local coefficients. Only the
coefficients are evaluated at the equator.
[PolarPart](FieldMatch/PolarPart.lean) assumes decay of the spatial
remainder against every continuous complex-linear functional on the cut
operators. It identifies the common finite part of the unvaried product.
No pointwise limit of its singular sum is used.

Write $b$ for the final logarithmic radius, $X$ for the initial value
at unit separation and $U(b),N(t),M(t)$ for the three inward readings.
The two primitive integrands already contain $\exp(-t)/2$.
With the corresponding band actions $P,q$,
[WeakStart](FieldMatch/WeakStart.lean) uses

$$
 X=U(b)+P\int_0^b N(t)\,dt+q\int_0^b M(t)\,dt .
$$

The two integrals have finite parts in the supplied weighted space.
Linearity and dual separation give the initial identity. This eliminates
the extra weighted Wilson word for $U$.
[SpatialGap](FieldMatch/SpatialGap.lean) combines the result with
the earlier compact stress and magnetic implications. With the
hypotheses below, the same strictly positive threshold gives the
rank-one vacuum projection on the whole sector and the lower bound
on nonzero invariant masses, in both parities.

## Remaining inputs and verification

[ArcExpansion](FieldMatch/ArcExpansion.lean) records the exact residuals.
The positive-time and spatial error bounds, finite mode hypothesis,
primitive expansions, weighted radial estimates, linear radial reading,
cut costs, local rotation data and tensor and point bounds are inputs.
The sampling section need not intertwine the stabilizer. In particular
the weight-two point law remains explicit. The continuum sector,
graded currents, local domains, graph locality, compact stress laws,
neutral exactness and magnetic estimates of the
[parent](overlap_angular_fields_dec28.md) are still required.
The intended application has the same massless SU(2) adjoint Majorana
half-overlap, fixed smooth collar, four antiperiodic spin axes, periodic
gauge links, zero angle, trivial imposed center, fixed orientation,
positive exponent, all saturations and one original signed normalization.
Take the cutoff limit at fixed selected period before the period limit.
Neither the construction nor H1 nor U1 is closed.

Use the [reproduction commands](overlap_angular_fields_dec28.md#reproduction)
at `c4154b6d` in a full clone. At `d9eaf500` I ran the clean two-worker
command through the previous 83-module endpoint. It reproduced the
1,267-module union and the 266-report angular audit. For `c4154b6d`
I checked `--sources-only` and ran `verify_match.py` with `--jobs 1`
and `--union` pointing to a local trust-zero rebuild of the identical
parent. The two parent object manifests agree. The extension imports
only the frozen parent and its own source list. Lean 4.19.0, commit
`6caaee842e94`, `--trust=0`. All 6,604 reports use only
`propext`, `Classical.choice` and `Quot.sound`.

| Checked graph | Modules | Reports | SHA-256 of inputs | SHA-256 of audit |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching extension | 118 | 385 | `fcc5d06d3b11f196f464030437ae1f84035fc5b4de1b7723ea40c7cb3896f9e2` | `4e28889439e2daed9aa4fd7673bf8c6b6ca1054086eb30a6babbdba3a85b6992` |

[Distinct internal AI review](spatial_fields_review_dec28.md) by
OpenAI Codex GPT-6 /root/heat_audit covers the proof and direct logs.
The subsequent replay above is my own check. No grade change.
