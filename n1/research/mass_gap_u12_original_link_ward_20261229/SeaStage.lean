import XuGap.SeaChange
import XuGap.WindowTest

/-!
# A valid window stage on the actual sea

All its measurability, integrability and algebraic conditions are
proved from elementary experiment data. The paid first moment and
the intact subword averages are kept as explicit numerical costs.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω] [Fintype I]
    (S : Experiment n I Ω) (p : Sizes)

def Experiment.budget :=
  p.factor * ∑ i, (√(S.average i / S.m) + (p.A+p.R))

def Experiment.stage (l : List I) : Stage ℂ l.length where
  Ω := Ω
  μ := S.μ
  I := I
  E := ℂ
  H := ℝ
  D := S.draw
  S := S.showAt
  l := l
  length := rfl
  M := p.M
  K := price (S.crude p) l.length
  δ := p.δ
  err := S.error p
  env := S.intact l

variable {S p} (h : S.Prepared p)
include h

theorem Experiment.Prepared.error_int : Integrable (S.error p) S.μ :=
  (integrable_finset_sum Finset.univ (fun i _ => h.change_int i)).const_mul p.factor

theorem Experiment.Prepared.error_total :
    (∫ z, S.error p z ∂S.μ) ≤ S.budget p := by
  unfold Experiment.error Experiment.budget
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => h.change_int i)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h.change_mean i)
    p.factor_nonneg

theorem Experiment.Prepared.valid (hδ : p.δ ≤ 1) (l : List I) :
    (S.stage p l).Valid := by
  refine ⟨p.large,p.small_nonneg,hδ,h.regular.residual_meas l,h.error_int,h.intact_int l,?_⟩
  change ∀ᵐ z ∂S.μ, 0 ≤ S.error p z ∧ (S.showAt z).Bounds p.M (S.error p z) p.δ ∧
    (S.draw z).envelope l (price (S.crude p) l.length) (S.intact l z)
  filter_upwards [S.support,h.bounds] with z hz F
  exact ⟨S.error_nonneg p z,F.display hz,F.envelope hz l⟩

theorem Experiment.Prepared.test (l : List I) (v : Ω → ℂ) (hv : AEMeasurable v S.μ)
    (hu : ∀ᵐ z ∂S.μ, ‖v z‖ ≤ 1) : (S.stage p l).Test v :=
  ⟨(h.regular.full_meas l).aestronglyMeasurable,hv.aestronglyMeasurable,hu⟩

omit h [Fintype I] in
theorem Experiment.expense_nonneg (S : Experiment n I Ω) (p : Sizes) (l : List I) : 0 ≤ expense l.length p.M
    (price (S.crude p) l.length) :=
  mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg
    (zero_le_one.trans (price_one (zero_le_one.trans p.large) _))
    (zero_le_one.trans (price_one (S.crude_nonneg p) _)))

theorem Experiment.Prepared.low (hδ : p.δ ≤ 1) (l : List I) :
    (S.stage p l).discrepancy ≤
      expense l.length p.M (price (S.crude p) l.length) * S.budget p +
        Window.small l.length p.δ * (∫ z, S.intact l z ∂S.μ) := by
  apply (Stage.cost (h.valid hδ l)).2.trans
  exact add_le_add (mul_le_mul_of_nonneg_left h.error_total (S.expense_nonneg p l)) le_rfl

theorem Experiment.Prepared.marked (hδ : p.δ ≤ 1) (l : List I)
    {r : ℕ} (q : Fin r → I × I) :
    Integrable (fun z => heights (S.showAt z) q ((S.draw z).low (S.showAt z) l)) S.μ ∧
    (S.stage p l).totalHigh q ≤
      markedExpense r l.length p.M (price (S.crude p) l.length) p.δ * (∫ z, S.error p z ∂S.μ)
      + markedSmall r l.length p.δ * (∫ z, S.intact l z ∂S.μ) :=
  Stage.marked_cost (h.valid hδ l) q (h.regular.high_meas l q)

#print axioms XuGap.Measured.Sea.Experiment.budget
#print axioms XuGap.Measured.Sea.Experiment.stage
#print axioms XuGap.Measured.Sea.Experiment.Prepared.error_int
#print axioms XuGap.Measured.Sea.Experiment.Prepared.error_total
#print axioms XuGap.Measured.Sea.Experiment.Prepared.valid
#print axioms XuGap.Measured.Sea.Experiment.Prepared.test
#print axioms XuGap.Measured.Sea.Experiment.expense_nonneg
#print axioms XuGap.Measured.Sea.Experiment.Prepared.low
#print axioms XuGap.Measured.Sea.Experiment.Prepared.marked

end XuGap.Measured.Sea
