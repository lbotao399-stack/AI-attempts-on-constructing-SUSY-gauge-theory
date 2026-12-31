# Exact same hard-two physical numerator/denominator with one soft insertion
Current #2453 actual source providers ActualHardTwoIntegral.lean (actual_hardTwo_integral, hardTwo_vacuum_ne), ActualOwnerOriginalHeldHaar432.lean (ownerGaugeKernelUnit). The following direct native composition consumes those actual literal modules, not any arbitrary Gaussian/partition assumed normalized. For every tame actual F, hard-two physical held R/MID fiber is unchanged by inserting one original normalized soft group kernel at actual MID predictor q(τ,V) plus actual normalized finite tag likelihoods w(τ,V). No extra hard noise, no independent MID law, no per-V division. Predictor q must be actual physical Q_s(V,τ) and original tag w for use in the target; finite identity holds for every such normalized table. The same insertion for vacuum proves identical signed denominator. Physical measurability/integrability of actual full marked reconstruction is separately required; this nested mass-one identity holds even before any numerical chart compression. Source-only, uncompiled.

```lean
import ActualHardTwoIntegral
import ActualOwnerOriginalHeldHaar432
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Complex
open Step17Source.Occupied.Reindex.HeldHaar
open scoped BigOperators
variable (N M : ℕ+) {Tag : Type} [Fintype Tag]

/-- One actual ordinary soft forward conditional kernel, on actual
    MID V, attached to the literal physical fine fiber integrand. -/
def actualOneSoftAugmented (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (y : ℝ) (w : Tag→Paper.GaugeField N→ℝ)
    (q : Tag→Paper.GaugeField N→Paper.GaugeField M) : ℂ :=
  ∫ V : Paper.GaugeField N, (∫ R : RField N,
    ∑ h : Tag, (w h V:ℂ) * (∫ W : Paper.GaugeField M,
      fiberIntegrand N β c F R V * (ownerRosterDensity y (q h V) W:ℂ)
        ∂Paper.gaugeMeasure M) ∂rMeasure N) ∂Paper.gaugeMeasure N

theorem actualOneSoftAugmented_eq (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (y : ℝ) (hy:0≤y) (w : Tag→Paper.GaugeField N→ℝ)
    (q : Tag→Paper.GaugeField N→Paper.GaugeField M)
    (hw:∀ V,∑ h:Tag,w h V=1) :
    actualOneSoftAugmented N M β c F y w q=hardTwoIntegral N β c F := by
  unfold actualOneSoftAugmented hardTwoIntegral fiberIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun V=>by
    apply integral_congr_ae
    exact ae_of_all _ fun R=>by
      have hW (h:Tag) : (∫ W:Paper.GaugeField M,
          fiberIntegrand N β c F R V * (ownerRosterDensity y (q h V) W:ℂ)
            ∂Paper.gaugeMeasure M) = fiberIntegrand N β c F R V := by
        rw [integral_const_mul,integral_ofReal,ownerGaugeKernelUnit M y hy,
          Complex.ofReal_one,mul_one]
      simp_rw [hW]
      rw [←Finset.sum_mul,←Complex.ofReal_sum,hw V,Complex.ofReal_one,one_mul]

theorem actualOneSoftTargetExpectation (β : ℝ) {c : Paper.SU2→ℝ}
    (hc:Paper.IsCutoff c)(F:Paper.GaugeField (N*2)→Paper.Grassmann N)(hF:Paper.Tame F)
    (y:ℝ)(hy:0≤y)(w:Tag→Paper.GaugeField N→ℝ)
    (q:Tag→Paper.GaugeField N→Paper.GaugeField M)(hw:∀ V,∑h:Tag,w h V=1):
    Paper.expectation β c F = actualOneSoftAugmented N M β c F y w q /
      actualOneSoftAugmented N M β c (fun _=>1) y w q := by
  rw [actualOneSoftAugmented_eq N M β c F y hy w q hw,
    actualOneSoftAugmented_eq N M β c (fun _=>1) y hy w q hw]
  exact actual_hardTwo_expectation N β hc F hF

theorem actualOneSoftVacuumNe (β:ℝ){c:Paper.SU2→ℝ}(hc:Paper.IsCutoff c)
    (y:ℝ)(hy:0≤y)(w:Tag→Paper.GaugeField N→ℝ)
    (q:Tag→Paper.GaugeField N→Paper.GaugeField M)(hw:∀ V,∑h:Tag,w h V=1):
    actualOneSoftAugmented N M β c (fun _=>1) y w q ≠ 0 := by
  rw [actualOneSoftAugmented_eq N M β c (fun _=>1) y hy w q hw]
  exact hardTwo_vacuum_ne N β hc

#print axioms actualOneSoftAugmented_eq
#print axioms actualOneSoftTargetExpectation
#print axioms actualOneSoftVacuumNe
end Step17Source.Occupied.HardTwo
```
Exact API names checked ownerGaugeKernelUnit, integral_const_mul and integral_ofReal. Complex.ofReal_sum may require simp_rw [Complex.ofReal_sum] in reverse or exact push_cast; hW simp_rw in finite tag sum. Physical y=ζκ with real ζ and actual noise κ, β precisely β_bare. w likelihood actual normalized conditional over all true MID tags; insert normalized auxiliary reference only at real physical coupling; complex trial continuation needs separate original analytic estimates, no arbitrary complex positive law. This exact identity preserves every full physical signed F, including raw ordered mixed fine/MID marks, not only scalar gauge tests. Actual subsequent selected conditional Gaussian and compensated scalar bookkeeping separate. No compiler claim.

Scope refinement: Tag here is the actual forward-predictor tag with normalized conditional table at MID V before W is drawn. Any separate tree-gauge choice/likelihood depending also on output W or raw R is inserted subsequently using its own normalized conditional sum at that held tuple, not folded into w(τ,V) or an additional soft kernel. If a genuine forward table also reads held R, the exact nested identity allows w,q to take R as extra argument with Σw(R,V)=1 at each R,V; do not assume such dependence absent without literal source. Physical use Q_s(V,τ) as in original actual compound. No outer joint integrability inferred from nested equality alone; actual tame F and Borel true probability kernel establish it separately.

### Literal all-degree sampled target word client
Existing ActualHardTwoMarks.lean.literalRenormWord_tame proves actual complete sampled field word (Z arbitrary finite matrix at this stage) tame; actual_hardTwo_correlation source already exact. Import this file too and use the following direct composition with actualOneSoftTargetExpectation, preserving literal MID a^4 and identical augmented vacuum for ALL x. Candidate source only.
```lean
theorem actualOneSoftTargetCorrelation (N M:ℕ+) {Tag:Type}[Fintype Tag] {k:ℕ}
    (a β:ℝ){c:Paper.SU2→ℝ}(hc:Paper.IsCutoff c)
    (Z:Matrix Paper.Field Paper.Field ℂ)(l:Fin k→Paper.Field)
    (f:(Fin k→Paper.Space)→ℂ)(y:ℝ)(hy:0≤y)
    (w:Tag→Paper.GaugeField N→ℝ)
    (q:Tag→Paper.GaugeField N→Paper.GaugeField M)(hw:∀V,∑h:Tag,w h V=1) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x:Fin k→Paper.Lattice N,(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
        (actualOneSoftAugmented N M β c (literalRenormWord N Z x l) y w q /
          actualOneSoftAugmented N M β c (fun _=>1) y w q) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=>(List.ofFn fun j=>∑m,Z (l j) m • Paper.latticeField (x j) U m).prod) =
    literalRenormWord N Z x l from rfl]
  rw [actualOneSoftTargetExpectation N M β hc _ (literalRenormWord_tame N Z x l)
    y hy w q hw]
```
ActualHardTwoMarks.rawPhysicalWord_eq and actual_joint_raw_marked_coefficient jointly separate scalar fine gauge factors from held MID letters BEFORE CAR conversion; no factorization of multiple gauge factors under physical probability. This all-degree exact composition pays raw first input and denominator, not complete dynamic all-degree corrected integrated bound or actual high W.
