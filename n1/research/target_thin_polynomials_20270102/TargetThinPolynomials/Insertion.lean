import TargetThinPolynomials.Options

/-! Restoring both summands of the torus reading. No cancellation or change of denominator occurs in this expansion. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
theorem at_slot (X : RawArray p K Z) (m n : ℕ) (e : X.R × Test)
    (U : GaugeField (K m n * 2)) :
    loadSlot (weight X m n) (atom X m n) e U =
    ∑ x : Lattice (K m n), ((p m / K m n : ℝ) : ℂ)^4 •
      (wrapped (p m) true e.2 (position (p m / K m n) x) • X.Φ m n e.1 x U +
       wrapped (p m) false e.2 (position (p m / K m n) x) •
         X.Φ m n (X.turn (-1,-1) • e.1) x U) := by
  unfold loadSlot combine
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [weight, atom, arm, if_true, Bool.false_eq_true, if_false,
    Pi.smul_apply,smul_add,smul_smul]

theorem eval_list {α : Type*} {k : ℕ+} (w : List α) (F : α → Observable k)
    (U : GaugeField (k * 2)) :
    (w.map F).prod U = (w.map fun i => F i U).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,Pi.mul_apply,ih]

theorem insert_eq (X : RawArray p K Z) (m n : ℕ) (w : Word X.R) :
    (w.map (loadSlot (weight X m n) (atom X m n))).prod = insertion X m n w := by
  funext U
  rw [eval_list]
  simp only [at_slot,insertion]

def projected (X : RawArray p K Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n t : ℕ) (w : Word X.R) :=
  expectation (β m n) c (w.map (loadSlot (weight X m n) (pieceAt X m n t))).prod

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.at_slot
#print axioms TargetThinPolynomials.eval_list
#print axioms TargetThinPolynomials.insert_eq
#print axioms TargetThinPolynomials.projected
