import ActualHardTwoMarks
import ActualLiteralPaperSoftKernel432
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.BigOperators

noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Complex Matrix
open Step17Source.Occupied.Reindex.HeldHaar
open scoped BigOperators

variable (N M : ℕ+) {Tag : Type} [Fintype Tag]

/-- One normalized actual soft draw, at the same held physical R,V.
    No new coarse/interacting law. -/
def actualOneSoftAugmented (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (y : ℝ) (w : Tag→RField N→Paper.GaugeField N→ℝ)
    (q : Tag→RField N→Paper.GaugeField N→Paper.GaugeField M) : ℂ :=
  ∫ V : Paper.GaugeField N, (∫ R : RField N,
    ∑ h : Tag, (w h R V:ℂ) *
      (∫ W : Paper.GaugeField M,
        fiberIntegrand N β c F R V *
          (ownerRosterDensity y (q h R V) W:ℂ)
        ∂Paper.gaugeMeasure M) ∂rMeasure N) ∂Paper.gaugeMeasure N

theorem actualOneSoftAugmented_eq (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (y : ℝ) (hy : 0≤y) (w : Tag→RField N→Paper.GaugeField N→ℝ)
    (q : Tag→RField N→Paper.GaugeField N→Paper.GaugeField M)
    (hw : ∀ R V,∑ h:Tag,w h R V=1) :
    actualOneSoftAugmented N M β c F y w q = hardTwoIntegral N β c F := by
  unfold actualOneSoftAugmented hardTwoIntegral fiberIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun V => by
    apply integral_congr_ae
    exact ae_of_all _ fun R => by
      have hW (h : Tag) :
          (∫ W : Paper.GaugeField M,
              fiberIntegrand N β c F R V *
                (ownerRosterDensity y (q h R V) W:ℂ)
                ∂Paper.gaugeMeasure M) =
            fiberIntegrand N β c F R V := by
        rw [integral_const_mul, integral_complex_ofReal,
          ownerGaugeKernelUnit M y hy, Complex.ofReal_one, mul_one]
      simp_rw [hW]
      rw [←Finset.sum_mul, ←Complex.ofReal_sum, hw R V,
        Complex.ofReal_one, one_mul]

theorem actualOneSoftTargetExpectation (β : ℝ) {c : Paper.SU2→ℝ}
    (hc : Paper.IsCutoff c) (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (hF : Paper.Tame F) (y : ℝ) (hy : 0≤y)
    (w : Tag→RField N→Paper.GaugeField N→ℝ)
    (q : Tag→RField N→Paper.GaugeField N→Paper.GaugeField M)
    (hw : ∀ R V,∑ h:Tag,w h R V=1) :
    Paper.expectation β c F =
      actualOneSoftAugmented N M β c F y w q /
      actualOneSoftAugmented N M β c (fun _=>1) y w q := by
  rw [actualOneSoftAugmented_eq N M β c F y hy w q hw,
    actualOneSoftAugmented_eq N M β c (fun _=>1) y hy w q hw]
  exact actual_hardTwo_expectation N β hc F hF

theorem actualOneSoftVacuumNe (β : ℝ) {c : Paper.SU2→ℝ}
    (hc : Paper.IsCutoff c) (y : ℝ) (hy : 0≤y)
    (w : Tag→RField N→Paper.GaugeField N→ℝ)
    (q : Tag→RField N→Paper.GaugeField N→Paper.GaugeField M)
    (hw : ∀ R V,∑ h:Tag,w h R V=1) :
    actualOneSoftAugmented N M β c (fun _=>1) y w q ≠ 0 := by
  rw [actualOneSoftAugmented_eq N M β c (fun _=>1) y hy w q hw]
  exact hardTwo_vacuum_ne N β hc

theorem actualOneSoftTargetCorrelation {k : ℕ}
    (a β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k→Paper.Field)
    (f : (Fin k→Paper.Space)→ℂ) (y : ℝ) (hy : 0≤y)
    (w : Tag→RField N→Paper.GaugeField N→ℝ)
    (q : Tag→RField N→Paper.GaugeField N→Paper.GaugeField M)
    (hw : ∀ R V,∑ h:Tag,w h R V=1) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k→Paper.Lattice N,
        (a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
          (actualOneSoftAugmented N M β c (literalRenormWord N Z x l) y w q /
            actualOneSoftAugmented N M β c (fun _=>1) y w q) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=>(List.ofFn fun j=>∑ m,Z (l j) m •
      Paper.latticeField (x j) U m).prod) =
        literalRenormWord N Z x l from rfl]
  rw [actualOneSoftTargetExpectation N M β hc _
    (literalRenormWord_tame N Z x l) y hy w q hw]

#print axioms actualOneSoftAugmented_eq
#print axioms actualOneSoftTargetExpectation
#print axioms actualOneSoftVacuumNe
#print axioms actualOneSoftTargetCorrelation
end Step17Source.Occupied.HardTwo
