import RetainedPaths.Activities

/-! The price of an individual long open occurrence is concentrated at its stored target. Short classes use the original field-independent open row. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

variable [DecidableEq Y]

def opening (ε : ℝ) (y : Y) : label A C k i → ℝ :=
  Sum.elim (fun _ => A.price i y)
    (Sum.elim (fun p => if y = p.1 then ε⁻¹ * (A.get i p.1).bound p.2.val else 0)
      (fun _ => 0))

theorem opening_nn (he : 0 < ε) (y : Y) (l : label A C k i) :
    0 ≤ opening A C k ε y l := by
  rcases l with r|(p|q)
  · exact A.nonneg i y
  · simp only [opening,Sum.elim_inr,Sum.elim_inl]
    split
    · exact mul_nonneg (inv_pos.mpr he).le ((A.get i p.1).nn _)
    · exact le_rfl
  · exact le_rfl

theorem opening_entry (ha : 0 ≤ α) (he : 0 < ε) (x : Ω) (y : Y) (l : label A C k i) :
    raise A C k ε l * ‖openRead A C k x i y l‖ ≤ opening A C k ε y l := by
  rcases l with r|(p|q)
  · exact layer_half (A.get i y) ha x r.val
  · simp only [opening,openRead,raise,Sum.elim_inr,Sum.elim_inl]
    split
    · exact mul_le_mul_of_nonneg_left ((A.get i p.1).controls x _) (inv_pos.mpr he).le
    · simp
  · simp [raise,openRead,opening]

theorem opening_total [Fintype Y] (o : A.cap s) (l : label A C k i) (ε : ℝ) :
    ∑ y, opening A C k ε y l ≤ openCap A C k s ε l := by
  rcases l with r|(p|q)
  · exact o i
  · simp [opening,openCap]
  · simp [opening,openCap]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.opening
#print axioms XuGap.RetainedPaths.opening_nn
#print axioms XuGap.RetainedPaths.opening_entry
#print axioms XuGap.RetainedPaths.opening_total
