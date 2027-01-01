import TargetLabelMotion.Minor
import TargetLabelMotion.Select

/-! One panel of fixed raw measurements suffices whenever arbitrary separated
spectator words can distinguish the 26 target directions. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}

def detectable (X : RawArray p N Z) (W : Word X.R → ℂ) : Prop :=
  ∀ a : Index → ℂ, a ≠ 0 → ∃ r : Slot X.R, W (r.fill (X.b (expand a))) ≠ 0

theorem read_combination (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (r : Slot X.R) (a : Index → ℂ) :
    (fun l : Index => W (r.fill (X.b (unit l)))) ⬝ᵥ a = W (r.fill (X.b (expand a))) := by
  obtain ⟨L,hL⟩ := limiting_row hc hp hS hW r
  simp only [dotProduct, hL, expand, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem can_detect (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {q : Index → Slot X.R} (hw : witness X c β φ ψ q) :
    detectable X W := by
  have hd := (exact_witness hp hS hW q).mp hw
  intro a ha
  by_contra! h
  apply ha
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  funext i
  exact (read_combination hc hp hS hW (q i) a).trans (h _)

theorem fixed_readings (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) :
    detectable X W ↔
    ∃ q : Index → Slot X.R, Function.Injective q ∧ witness X c β φ ψ q := by
  refine ⟨fun ha => ?_,fun ⟨_,_,e⟩ => can_detect hc hp hS hW e⟩
  let v : Slot X.R → Index → ℂ := fun r l => W (r.fill (X.b (unit l)))
  have h : ∀ a b : Index → ℂ, (∀ r, v r ⬝ᵥ a = v r ⬝ᵥ b) → a = b := by
    intro a b he
    by_contra hne
    obtain ⟨r,hr⟩ := ha (a-b) (sub_ne_zero.mpr hne)
    apply hr
    rw [← read_combination hc hp hS hW, dotProduct_sub]
    exact sub_eq_zero.mpr (he r)
  obtain ⟨q,hq,hd⟩ := select v h
  exact ⟨q,hq,(exact_witness hp hS hW q).mpr hd⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.detectable
#print axioms TargetLabelMotion.read_combination
#print axioms TargetLabelMotion.can_detect
#print axioms TargetLabelMotion.fixed_readings
