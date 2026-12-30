import RetainedPaths.FixedRead

/-! Reserve one ball per short occurrence, and the full two-walk charge and a quarter exponential on each long path. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

def fee (χ : ℝ) : label A C k i → ℝ :=
  Sum.elim (fun r => Real.exp (χ+(r.val:ℝ)/4))
    (Sum.elim (fun p => Real.exp (2*χ+α*(A.get i p.1).length p.2.val/2))
      (fun p => Real.exp (2*χ+α*(C.get i p.1).length p.2.val/2)))

def charge (s b h χ : ℝ) (l : label A C k i) := fee A C k χ l * cost A C k s b h 0 l

theorem fee_ge (ha : 0 ≤ α) (hc : 0 ≤ χ) (l : label A C k i) : 1 ≤ fee A C k χ l := by
  rcases l with r|(p|p)
  · exact Real.one_le_exp_iff.mpr (show 0 ≤ χ+(r.val:ℝ)/4 by positivity)
  · exact Real.one_le_exp_iff.mpr (add_nonneg (show 0 ≤ 2*χ by positivity)
      (div_nonneg (mul_nonneg ha ((A.get i p.1).len _)) (by norm_num)))
  · exact Real.one_le_exp_iff.mpr (add_nonneg (show 0 ≤ 2*χ by positivity)
      (div_nonneg (mul_nonneg ha ((C.get i p.1).len _)) (by norm_num)))

theorem charge_nn (hs : 0 ≤ s) (hh : 0 ≤ h) (b χ : ℝ) (l : label A C k i) :
    0 ≤ charge A C k s b h χ l := by
  rcases l with r|(p|p)
  · simp only [charge,fee,cost,Sum.elim_inl]
    positivity
  · exact mul_nonneg (Real.exp_pos _).le (add_nonneg le_rfl
      (mul_nonneg hh ((A.get i p.1).nn _)))
  · exact mul_nonneg (Real.exp_pos _).le (add_nonneg le_rfl ((C.get i p.1).nn _))

theorem short_price (s b h χ : ℝ) (i : Fin n) (r : Fin (k+1)) :
    charge A C k (i := i) s b h χ (.inl r) =
    (Real.exp (-(1:ℝ)/4))^r.val * (Real.exp χ * (Real.sqrt (1+b^2)*(1+h*s))) := by
  simp only [charge,fee,cost,Sum.elim_inl]
  rw [← mul_assoc,← Real.exp_add,← Real.exp_nat_mul,← mul_assoc _ (Real.exp χ),← Real.exp_add]
  congr 2
  ring

theorem send_price (s b h χ : ℝ) (p : sends C k i) :
    charge A C k (i := i) s b h χ (.inr (.inr p)) = longRow C i χ (k+1) p := by
  simp only [charge,fee,cost,Sum.elim_inr,zero_add]
  rfl

theorem open_price (s b h χ : ℝ) (p : sends A k i) :
    charge A C k (i := i) s b h χ (.inr (.inl p)) = h * longRow A i χ (k+1) p := by
  simp only [charge,fee,cost,Sum.elim_inr,Sum.elim_inl,zero_add]
  rw [mul_left_comm]
  rfl

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.fee
#print axioms XuGap.RetainedPaths.charge
#print axioms XuGap.RetainedPaths.fee_ge
#print axioms XuGap.RetainedPaths.charge_nn
#print axioms XuGap.RetainedPaths.short_price
#print axioms XuGap.RetainedPaths.send_price
#print axioms XuGap.RetainedPaths.open_price
