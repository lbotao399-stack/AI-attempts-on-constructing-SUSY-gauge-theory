import Recovered.Word
import XuGap.ActualStationaryCompleteFamilyBudget948

/-! Countable original coefficient families at their own decay rate. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
variable {X M L : Type*} {F : Family X M L k} {d : X → X → ℝ}
variable {ρ : X → M → ℝ} {z : M → LoopSlot n}

/-- Only a word made entirely of winding slots needs a length certificate. -/
def charged (F : Family X M L k) (d : X → X → ℝ) (ρ : X → M → ℝ)
    (z : M → LoopSlot n) : Prop :=
  ∀ x y l, (∀ m ∈ F.marks x y l, (z m).long = true) →
    (k:ℝ)*n ≤ completeRadius d ρ x y (F.marks x y l)

omit [NeZero n] in
theorem intrinsic (F : Family X M L k) (hd : ∀ x y, 0 ≤ d x y)
    (hw : ∀ x m, (z m).long = true → (n:ℝ) ≤ ρ x m) :
    charged F d ρ z := by
  intro x y l h
  have b := length_cost z (ρ x) (hw x) (F.marks x y l) h
  rw [F.degree] at b
  exact b.trans (le_add_of_nonneg_left (hd x y))

theorem term_bound (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (hd : ∀ x y, 0 ≤ d x y) (hp : ∀ x m, 0 ≤ ρ x m) (ha : 0 ≤ a)
    (hw : charged F d ρ z) (h : window n k a) (x y : X) (l : L) :
    ‖eval (sample A z) (F.coefficient x y l) (F.marks x y l)‖ ≤
      cost F d ρ a x y l * (markPrice s * (n:ℝ)⁻¹^2) := by
  have hr := completeRadius_nonneg d ρ hd hp x y (F.marks x y l)
  have u := word_cost q z (F.marks x y l) hr ha (hw x y l) h
  rw [eval,norm_mul,cost,mul_comm (rootedWeight _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left u (norm_nonneg _)

theorem family_sum (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (hd : ∀ x y, 0 ≤ d x y) (hp : ∀ x m, 0 ≤ ρ x m) (ha : 0 ≤ a)
    (hw : charged F d ρ z) (h : window n k a)
    (hs : ∀ x y, Summable (cost F d ρ a x y)) :
    F.absRead (sample A z) ∧ ∀ x y,
    ‖F.read (sample A z) x y‖ ≤
      (∑' l, cost F d ρ a x y l) * (markPrice s * (n:ℝ)⁻¹^2) := by
  have H (x y : X) := (hs x y).mul_right (markPrice s * (n:ℝ)⁻¹^2)
  have e := term_bound q hd hp ha hw h
  have u : F.absRead (sample A z) := fun x y =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (e x y) (H x y)
  refine ⟨u,fun x y => ?_⟩
  rw [Family.read, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (u x y)).trans ((u x y).tsum_le_tsum (e x y) (H x y))

#print axioms XuGap.MagneticGrid.Recovered.charged
#print axioms XuGap.MagneticGrid.Recovered.intrinsic
#print axioms XuGap.MagneticGrid.Recovered.term_bound
#print axioms XuGap.MagneticGrid.Recovered.family_sum

end XuGap.MagneticGrid.Recovered
end
