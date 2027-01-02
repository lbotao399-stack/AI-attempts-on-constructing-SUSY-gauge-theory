import RetainedPaths.SlotLabels
import SignedRows.LayerTable

/-! A positive auxiliary parameter scales a specified long choice in the signed table. The limit will remove the unused creation or contraction cost at that occurrence. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

def raise (ε : ℝ) : label A C k i → ℝ :=
  Sum.elim (fun r => Real.exp ((r.val:ℝ)/2)) (fun _ => ε⁻¹)

def openCap (s ε : ℝ) : label A C k i → ℝ :=
  Sum.elim (fun _ => s) (Sum.elim
    (fun p => ε⁻¹ * (A.get i p.1).bound p.2.val) (fun _ => 0))

def pairCap (b ε : ℝ) : label A C k i → ℝ :=
  Sum.elim (fun _ => b) (Sum.elim (fun _ => 0)
    (fun p => ε⁻¹ * (C.get i p.1).bound p.2.val))

def cost (s b h ε : ℝ) : label A C k i → ℝ :=
  Sum.elim (fun r => Real.exp (-(r.val:ℝ)/2)*(Real.sqrt (1+b^2)*(1+h*s)))
    (Sum.elim (fun p => ε+h*(A.get i p.1).bound p.2.val)
      (fun p => ε+(C.get i p.1).bound p.2.val))

theorem raise_pos (he : 0 < ε) (l : label A C k i) :
    0 < raise A C k ε l := by
  cases l <;> simp only [raise, Sum.elim_inl, Sum.elim_inr] <;> positivity

theorem cost_at (he : 0 < ε) (l : label A C k i) :
    Real.sqrt (1+(pairCap A C k b ε l)^2)*(1+h*openCap A C k s ε l) ≤
      raise A C k ε l * cost A C k s b h ε l := by
  rcases l with r|(p|p)
  · simp only [raise,cost,pairCap,openCap,Sum.elim_inl]
    rw [← mul_assoc, ← Real.exp_add, show (r.val:ℝ)/2 + -(r.val:ℝ)/2 = 0 by ring,
      Real.exp_zero, one_mul]
  · simp only [raise,cost,pairCap,openCap,Sum.elim_inr,Sum.elim_inl,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero,Real.sqrt_one,one_mul]
    rw [mul_add,inv_mul_cancel₀ he.ne',mul_left_comm h]
  · simp only [raise,cost,pairCap,openCap,Sum.elim_inr,mul_zero,add_zero,mul_one]
    rw [mul_add,inv_mul_cancel₀ he.ne']
    have hp := mul_nonneg (inv_pos.mpr he).le ((C.get i p.1).nn p.2.val)
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hp]⟩

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.raise
#print axioms XuGap.RetainedPaths.openCap
#print axioms XuGap.RetainedPaths.pairCap
#print axioms XuGap.RetainedPaths.cost
#print axioms XuGap.RetainedPaths.raise_pos
#print axioms XuGap.RetainedPaths.cost_at
