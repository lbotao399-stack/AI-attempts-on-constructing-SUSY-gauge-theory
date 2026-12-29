import Mathlib

/-! Literal one physical partition and field-independent offsets
at every scale. Original lower bound at reference transported using
same exact scalar increments, no independent renormalization. -/
noncomputable section
namespace XuGap.ActualU03ScalarTransport948
open scoped BigOperators

def comp (Z:ℝ) (u:ℝ):ℝ:=Real.exp (-u)*Z

theorem offset_telescope (u:ℕ→ℝ) (d:ℕ→ℝ)
    (h:∀ j,|u (j+1)-u j|≤d j) :
    ∀ s,|u s-u 0|≤∑ j∈Finset.range s,d j := by
  intro s
  induction s with
  | zero=>simp
  | succ s ih=>
    rw [Finset.sum_range_succ]
    have e:u (s+1)-u 0=(u (s+1)-u s)+(u s-u 0):=by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [h s,ih])

theorem normalized_all_scales (Z:ℝ) (u V w:ℕ→ℝ) (A:ℝ)
    (hA:0≤A) (_hV:∀ s,0≤V s) (hmono:∀ j s,j≤s→V j≤V s)
    (hw:∀ s,0≤w s) (hstep:∀ j,|u (j+1)-u j|≤w j*V j)
    (h0:Real.exp (-A*V 0)≤comp Z (u 0)) :
    ∀ s,Real.exp (-(A+∑ j∈Finset.range s,w j)*V s)≤comp Z (u s) := by
  intro s
  have ht:=offset_telescope u (fun j=>w j*V j) hstep s
  have he : ∑ j∈Finset.range s,w j*V j ≤ (∑ j∈Finset.range s,w j)*V s := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hmono j s (Finset.mem_range.mp hj).le) (hw j)
  have hOff : u s-u 0≤(∑ j∈Finset.range s,w j)*V s := (le_abs_self _).trans (ht.trans he)
  have hs : -(A+∑ j∈Finset.range s,w j)*V s≤ -(u s-u 0)-A*V 0 := by
    nlinarith only [hOff,mul_le_mul_of_nonneg_left (hmono 0 s (Nat.zero_le _)) hA]
  calc
    _≤Real.exp (-(u s-u 0)-A*V 0):=Real.exp_le_exp.mpr hs
    _=Real.exp (-(u s-u 0))*Real.exp (-A*V 0):=by rw [←Real.exp_add]; congr 1; ring
    _≤Real.exp (-(u s-u 0))*comp Z (u 0):=mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)
    _=comp Z (u s):=by unfold comp; rw [←mul_assoc,←Real.exp_add]; congr 2; ring

theorem actual_ratio_cancel (Z:ℝ) (u:ℝ) (hZ:Z≠0) (marked:ℝ) :
    (Real.exp (-u)*marked)/comp Z u=marked/Z := by
  unfold comp
  field_simp [Real.exp_ne_zero,hZ]; ring

end XuGap.ActualU03ScalarTransport948
end
#print axioms XuGap.ActualU03ScalarTransport948.normalized_all_scales
#print axioms XuGap.ActualU03ScalarTransport948.actual_ratio_cancel
