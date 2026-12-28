# Scientific scope review of graded radial products at sharp energy cuts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [radial_probe](FieldMatch/RadialProbes.lean) 74–109,
[radial_products](FieldMatch/RadialProducts.lean) 49–69 and
[gap_of_radial_products](FieldMatch/RadialGap.lean) 51–134.
I read the three new Graded and seven new Radial modules. The proof
identifies all eight ordered products at fixed positive energy and
fixed nonzero separation. It recovers the two radial cut identities
when the proposed Wilson fields satisfy the diagonal averages.
Those matching conditions retain exact mathematical content. I
checked their converse separately in Lean below.

| Item | Git identifier |
|---|---|
| Main input | 1871d8976efcac9145143702fface10f7159507b |
| Reviewed commit | 5da7e7ab49e360398e9038131b195de0b31c3f18 |
| Root tree | 533372a58a35e12fd50c44bbd8620405fe56a543 |
| FieldMatch tree | 3c05730b1e4de8343be7c52a5f4b7b21f851556f |
| GradedAxis.lean | b88db824272e0120a6cb65157afcb3aff56d60b0 |
| GradedLimit.lean | a3236b62d460a316f701e6aff654fdf674a55cea |
| GradedSpacelike.lean | eccc5d19958a700e21516dddc707da4b631c63c3 |
| RadialProduct.lean | 5fd41e4231933c21cbf8e82d9447268426123fac |
| RadialSlots.lean | 00788e96696c0d792c16ac1bb65d9d69e34c3bd6 |
| RadialProbes.lean | e36732985782e11d73b9564e90cbc5d338b8ef4f |
| RadialProducts.lean | d094808e52f207d6f21c191ca966e9ed078a1bac |
| RadialMeans.lean | ca223d44e7029c08a52414acfafc5e3795a9b92c |
| RadialExpansion.lean | fcd4d83bc336408e9c1fe3324068ee18057aa7df |
| RadialGap.lean | 96c916f354da8324aa69b5d115f0674290a0b1de |

## Exchange, locality and limits

For smeared operators $X,Y$, the [phase](../mass_gap_formal_20261227/XuGap/TimeWord.lean)
$\eta$ is $-1$ for two odd factors and $1$ otherwise.
[Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
2002–2004 and 4558–4563 requires graded locality of all four bounded
coordinates of each closed graph. [LineLocal](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/LineLocal.lean)
52–62 gives the product relation on the common smooth domain.
For limiting spacelike points $x,y$, [GradedSpacelike](FieldMatch/GradedSpacelike.lean)
28–78 takes
$$
 r=(\|\mathbf x-\mathbf y\|-|x_0-y_0|)/16>0.
$$
The strict inequality with $8r$ in place of $16r$ persists near
$x,y$. [EdgeLocal](FieldMatch/EdgeLocal.lean) 30–42 puts the compact
time smears inside two spacelike diamonds of radius $4r$ for
all translations $|\tau|\le 2r$ once the smear index is large.

For the Hamiltonian $H$, [HeatMatch](FieldMatch/HeatMatch.lean) 35–48
identifies the cut $P_d$ and $U=e^{-i\tau H}$ in both descriptions.
[GradedAxis](FieldMatch/GradedAxis.lean) 33–70 gives on the axis
$$
 (U^{-1}XU)Y=\eta Y(U^{-1}XU)
 \quad\Longrightarrow\quad
 P_d X U Y P_d=\eta P_d U Y U^{-1} X U P_d.
$$
This puts $\eta$ only on the reversed order. Both exterior factors
have the same time sign. [EdgePaste](FieldMatch/EdgePaste.lean) 28–77
matches the one-sided derivatives by taking slopes on the axis.
The two operators compared in [GradedLimit](FieldMatch/GradedLimit.lean)
31–45 share the phase, so it cancels in the difference norm.

For single-field polynomial degrees $k,l$, put $n=k+l+2$ as in
[EdgeDisk](FieldMatch/EdgeDisk.lean) 36–73. On $|z|=r$,
$|(z^2+r^2)^n|=(2r|\Re z|)^n$. On the real interval $[-r,r]$
the weight is at least $r^{2n}$. [EdgeWeight](FieldMatch/EdgeWeight.lean)
43–66 thus gives uniform Cauchy control up to zero. At zero the
product is $P_dXY P_d$. There is no intermediate $P_d$.

[GradedLimit](FieldMatch/GradedLimit.lean) 47–81 proves norm convergence
at zero before using `limUnder` as a limit value. The joint filter
controls the moving sites and the smear index independently.
[EdgeLimits](FieldMatch/EdgeLimits.lean) 27–61 then removes that
index using the fixed positive-time limit. [RadialProduct](FieldMatch/RadialProduct.lean)
35–96 matches each individual order via [edge_half_value](FieldMatch/EdgeMixed.lean)
38–49 and uniqueness of the positive-time norm limit as the intermediate
energy tends to infinity. At positive time $s$ both exterior lifts
are $e^{sHP_d/2}$ and converge to the identity at fixed $d>0$.
Only phase $+1$ admits arbitrary scalar shifts in this argument.
The other branch requires both shifts to vanish.

## Eight words and the scalar offset

[GeneratedProbes](FieldMatch/GeneratedProbes.lean) 42–71 identifies
labels 0 through 3 with the centered scalar $\phi-v\mathbf1$,
ray current $a$, one-form $e$ along $w$, and moving primitive $b$.
Their parities are even, odd, odd, even. The scalar vacuum value
is $v$. [RadialProbes](FieldMatch/RadialProbes.lean) 41–72 applies
[four_matches](FieldMatch/SameMultiplet.lean) and
[band_match](FieldMatch/CutPowers.lean) at every positive cut.
Only slot 0 adds $vP_d$. This agrees with the original
[test site](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TestDescent.lean)
73–89 and [RadialSlots](FieldMatch/RadialSlots.lean) 28–81 at every smear index.

For a spatial unit direction $w$ and finite real $t$, write $+,-$
for the sites $\pm e^{-t}w/2$. The reflected coordinate sign in
[EdgeEquator](FieldMatch/EdgeEquator.lean) 42–66 gives this order.
With $S=\phi$ the restored scalar, the original
[tags](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TimeFamilies.lean)
32–33 and [words](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/EightWords.lean)
32–44 give

| Index | Ordered product | Exchange phase |
|---|---|---|
| 0 | $b_+ S_-$ | $+1$ |
| 1 | $S_+ b_-$ | $+1$ |
| 2 | $e_+ a_-$ | $-1$ |
| 3 | $a_+ e_-$ | $-1$ |
| 4 | $a_+ S_-$ | $+1$ |
| 5 | $S_+ a_-$ | $+1$ |
| 6 | $e_+ S_-$ | $+1$ |
| 7 | $S_+ e_-$ | $+1$ |

The fields retain the fixed velocity $w$ while the argument of
`ordered_coordinates` approaches $w$ through positive time. The
[ordered definitions](FieldMatch/OrderedDisplacement.lean) 34–47
and [inward definitions](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/InwardWords.lean)
34–46 coincide after the limit. In sharp-band product notation,
for the site family $x$ and $d>0$,
$$
 \begin{aligned}
 \mathrm{inwardN}(x,d,t)
   &=\frac{e^{-t}}2 P_d(e_+S_- - S_+e_-)P_d,\\
 \mathrm{inwardM}(x,d,t)
   &=\frac{e^{-t}}2 P_d(b_+S_- - S_+b_- + e_+a_- + a_+e_-)P_d .
 \end{aligned}
$$
Each compression denotes the norm limit of the smeared product.
The two odd terms have the same sign
because $-e_-a_+=a_+e_-$ at spacelike separation. The proof keeps
the displayed order throughout the positive-time approach.

Kai Xu v2, lines 1610–1632, distinguishes the displacement before
and after subtracting the linear vacuum terms. The present limits
use the former. At the level of the smeared products, replacing
$S$ by $S-v\mathbf1$ subtracts exactly
$$
 \frac{e^{-t}}2v(e_+-e_-),\qquad
 \frac{e^{-t}}2v(b_+-b_-)
$$
from the first and second radial expressions respectively.
[RelativeMotion](../mass_gap_formal_20261227/XuGap/RelativeMotion.lean)
58–79 and [ActualSegment](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/ActualSegment.lean)
57–65 keep track of the choice of centering. The radius in the
spacelike argument is $e^{-t}/16$ here. Uniform control as $t$
tends to infinity does not follow from this fixed-separation limit.

## Diagonal means and the exact remaining premise

[RadialMeans](FieldMatch/RadialMeans.lean) 26–62 allows an integrable
scalar reading $f$ under a probability measure depending on the smooth
vector, the word, the band, time and tolerance. Suppose the proposed
value $a$ differs from the positive-time limit $b$. Choose a radius
$\delta>0$ on which $|f-b|<|a-b|/2$ in the open half-space.
At tolerance $\min(\delta,|a-b|/2)$ the measure gives
$$
 |a-b|\le\left|a-\int f\,d\mu\right|+\int|f-b|\,d\mu
 < |a-b|/2+|a-b|/2 .
$$
Thus every smooth diagonal agrees. [TraceDiagonal](FieldMatch/TraceDiagonal.lean)
27–37 uses density and complex polarization, which work without
self-adjointness. Conversely, once the norm trace exists, Dirac
measures on $w+s e_0$ for small $s>0$ recover the means, where
$e_0$ is the time unit vector. These tests therefore reformulate the
exact radial matching problem on the canonical fields.

[RadialExpansion](FieldMatch/RadialExpansion.lean) 58–122 requires
the second reading for every positive cut, the first for all
sufficiently small positive cuts up to one, both for every $t\ge0$.
I compared the definitions and theorem declarations bytewise with
[InteriorExpansion](FieldMatch/InteriorExpansion.lean) and
[InteriorGap](FieldMatch/InteriorGap.lean) after accounting for
the renamed declarations, removal of the explicit site argument
and its two local constructions, and substitution of these two tests.
The two tests concern the displayed combinations. They require no
independent averaging law for each of the eight products.
The shared tuple is still chosen after both finite probe lists.
The same positive threshold gives the vacuum projection and the
nonzero joint-support invariant mass inequality in both descriptions.

The physical realization, magnetic and pair hypotheses, current
and stress laws, spin matching, graded labels, locality, cyclicity,
angular and arc estimates, finite modes, tensor and point expansions
and [Wilson words](../mass_gap_formal_20261227/XuGap/WilsonWord.lean)
29–41 with their decay and the above matching remain required.
No construction score or unconditional U1 follows.

## Verification and independent converse

The base retains [the previous review](orbit_review_dec28.md) and
FieldMatch tree `7224f7fa00c9389035c501ce68292fd6456ae02e`.
The [union driver](FieldMatch/verify_union.py) pins transfer
`03b11175347e48548a4370d8c6b165182f017add`, its physical parent
`7b72523421c6cbf519dd818ef1742df0d329fef5` and spin
`ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8`. I matched all 918
spin pins to the 1,347-module manifest in #1358. None of its 429
additional modules is in this plan. The official
[conditional H1 theorem](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean)
has blob `a2aa7eca09ceb1d0545ef43d547dcc7d0499a157`. Its package
tree `3a3931c80a458f0cf04c2de9cfecdb2a48f0ff97` is unchanged.
The [official rubric](../mass_gap_formal_20261227/SCORE.md)
records 92/100 and zero weight for H1. This branch calls the
preceding FieldMatch theorem independently of that H1 composition.

I ran `git diff --check`, `git cat-file --batch` and isolated Python
comparisons of 1,566 unique frozen Lean sources plus two reconstructed
aggregates. I matched all 1,267 union modules and 6,219 reports
and all 291 prior matching modules and 959 reports to their audits.
All 301 matching modules with 981 reports are reachable from
`RadialGap`. All ten new source files match the direct runs.
The 22 new reports list only `propext`, `Classical.choice` and
`Quot.sound`. The full extension replay is supervised by the author.

I independently checked 384 exact four-state Laurent polynomial axis
identities using two fermionic modes and the parity string on the
second mode. The 96 odd pairs included 48 failures when the grade
was reversed. An intermediate cut changed 24 odd products at zero
time. Reversing one exterior time sign failed 223 cases. All 24
scalar restoration checks passed. The controls used energy pairs $(1,3),(2,5),(3,4),(4,1)$,
all four spectral thresholds and $v=0,2,-3$. The zero-energy cut
is an additional finite check outside the stated $d>0$ limit.

I also ran the following independent check with Lean 4.19.0
`lean -j1 --trust=0 --stdin` on the staged imports. Its single
axiom report contains the same three axioms above.

```lean
import RadialMeans

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap.EnergyUnits
open Compose UniformGradient
open Continuum (Sector)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {w : Momentum} {A : Momentum → (H →L[ℂ] H)} {B C : (H →L[ℂ] H)}

theorem radial_diagonal_audit_5da7e7ab (s : Sector D) (h₀ : w 0 = 0)
    (lim : Tendsto A (𝓝[{u : Momentum | 0 < u 0}] w) (𝓝 C)) :
    radial_diagonal D w A B ↔ B = C := by
  refine ⟨fun h => radial_identify s h lim, ?_⟩
  rintro rfl x ε he
  let u := fun r : ℝ => w + r • EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have h : Continuous u := by
      unfold u
      fun_prop
    simpa [u] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < u r 0 := by
    filter_upwards [self_mem_nhdsWithin] with r h
    simpa [u,h₀] using (show 0 < r from h)
  have hpath : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[{u : Momentum | 0 < u 0}] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,hp⟩
  have ht : Tendsto (fun r => ⟪(x:H), A (u r) x⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 ⟪(x:H),B x⟫_ℂ) :=
    ((innerSL ℂ (x:H)).comp (ContinuousLinearMap.apply ℂ H (x:H))).continuous.continuousAt.tendsto.comp
      (lim.comp hpath)
  obtain ⟨r,hp',hu',ht'⟩ := (hp.and ((Metric.tendsto_nhds.mp hu ε he).and
    (Metric.tendsto_nhds.mp ht ε he))).exists
  refine ⟨Measure.dirac (u r),inferInstance,?_,integrable_dirac,?_⟩
  · rw [ae_dirac_eq]
    exact ⟨hp',hu'⟩
  rw [integral_dirac,dist_comm]
  exact ht'

#print axioms XuGap.EnergyUnits.radial_diagonal_audit_5da7e7ab
end XuGap.EnergyUnits
```

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | ba632df462a24f7ff6ac7a78fce1bdd54e7ee7aeb9e8a816615d4e3ccbb79ac6 |
| [Matching driver](FieldMatch/verify_match.py) | 016f0e29406f4a202d9dd5ec01f3baa4c1ca1067c94b90829fc5cb06638a6793 |
| Matching inputs | da7f28b1d1c7c9734e02f8b562bb4e52961dc320aa780d95559b38f8713e573d |
| Ten direct logs, sorted compact JSON pairs of module and SHA-256 | d007a1173aedf296aa5f9ae433f6c8109b2b45107d6759625d78d02199af4472 |
| Independent Lean source | d3323d63c93fb4be32a163d21d0b123e46d21137b1aa287a3d5856bed18fd67d |
| Independent Lean report | bae32e9882cae26b7bb1d6b8626c8233c243e2e6508f09a492393b19c7aff6e0 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
