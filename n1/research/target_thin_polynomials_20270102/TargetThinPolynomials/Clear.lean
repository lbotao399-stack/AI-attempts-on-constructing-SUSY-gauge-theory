import TargetThinPolynomials.Framed
import TargetThinAnnihilator.PhysicalTransfer

/-! Separation of marked balls supplies the entire support condition for the original, unreduced ordered product. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {α : Type*} {w : List α} {t : α → ℕ}
  {x : α → Lattice (K m n)} {v : α → X.R}
theorem away {a b : α} {r : ℕ} (hr : 0 < r) (h : clearance t x r a b)
    (ha : reaches X (t a) (v a)) (U : GaugeField (K m n * 2)) :
    freeOf (balls t x b) (X.Φ m n (v a) (x a) U) := by
  intro i hi
  have hx : t a < distance i.1 (x a) :=
    lt_of_not_ge fun hh => across_ne t x hr h (mem_ball.mpr hh) hi
  exact ha m n (x a) i hx U i rfl rfl

theorem split_sites {r : ℕ} (hr : 0 < r) (hw : w.Pairwise (clearance t x r))
    (ha : ∀ a ∈ w, reaches X (t a) (v a)) (U : GaugeField (K m n * 2)) :
    separatePieces (balls t x) (fun a => X.Φ m n (v a) (x a) U) w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hw
    refine ⟨?_,?_,ih h₂ (fun i hi => ha i (.tail a hi))⟩
    · intro i hi
      obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp hi
      exact away (v := v) hr (h₁ b hb) (ha a List.mem_cons_self) U i hi
    · intro b hb
      have rev : clearance t x r b a := by
        unfold clearance
        rw [Nat.add_comm (t b),dist_swap]
        exact h₁ b hb
      exact away (v := v) hr rev (ha b (.tail a hb)) U

theorem live_sites {r : ℕ} (hr : 0 < r) (hw : w.Pairwise (clearance t x r))
    (ha : ∀ a ∈ w, reaches X (t a) (v a)) :
    clearWord t x (fun a => X.Φ m n (v a) (x a)) w 1 1 β c := by
  intro U _
  refine ⟨split_sites (v := v) hr hw ha U,?_,?_⟩ <;>
    intro i hi <;> exact map_one _

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.away
#print axioms TargetThinPolynomials.split_sites
#print axioms TargetThinPolynomials.live_sites
