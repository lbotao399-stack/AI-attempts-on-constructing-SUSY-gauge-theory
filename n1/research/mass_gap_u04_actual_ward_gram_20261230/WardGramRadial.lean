import XuGap.WardGramGronwall

/-!
# Sharp upper-endpoint Gronwall for a linear profile in the radius

Keep the factor y at the right endpoint. Summing the mesh gives the
one-half in the exponent even if the response is singular at zero.
-/

noncomputable section
open Filter Topology
namespace XuGap.WardGram

def RadialSlope (F : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x < y → y ≤ 1 → F y - F x ≤ D * (y-x) * y * F y

theorem radial_step {u v y D b N : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hD : 0 ≤ D) (hb : 0 ≤ b) (hn : 0 < N)
    (hd : D * (1+b/N) ≤ b)
    (h : v-u ≤ D/N*y*v) :
    v ≤ Real.exp (b/N*y) * u := by
  apply mesh_step hu hv (by positivity) h
  calc
    _ ≤ D/N*y * (1+b/N) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hy')) (by positivity)
    _ = (D*(1+b/N))/N*y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hn.le) hy

theorem radial_sum {F : ℝ → ℝ} {D b : ℝ} (hF : ∀ x, 0 ≤ F x) (hD : 0 ≤ D)
    (h : RadialSlope F D) (hb : 0 ≤ b)
    {N : ℕ} (hn : 0 < (N:ℝ)) (hd : D * (1+b/N) ≤ b) :
    F 1 ≤ Real.exp (b * (1+1/N) / 2) * F 0 := by
  have bound (j : ℕ) (hj : j ≤ N) :
      F (j/N) ≤ Real.exp (b * j * (j+1:ℝ) / (2 * (N:ℝ)^2)) * F 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu : ((j+1:ℕ):ℝ)/N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
      have hv : (j:ℝ)/N < ((j+1:ℕ):ℝ)/N :=
        (div_lt_div_iff_of_pos_right hn).mpr (by push_cast;linarith)
      have ht := h _ _ (by positivity) hv hu
      rw [show ((j+1:ℕ):ℝ)/N - (j:ℝ)/N = 1/(N:ℝ) by rw [← sub_div,Nat.cast_succ,add_sub_cancel_left],
        ← mul_div_assoc D 1,mul_one] at ht
      have hm := radial_step (hF _) (hF _) (by positivity) hu hD hb hn hd ht
      apply hm.trans
      rw [show b * ((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ)+1) / (2 * (N:ℝ)^2) =
        b/N*(((j+1:ℕ):ℝ)/N) + b * j * (j+1:ℝ) / (2 * (N:ℝ)^2) by push_cast;ring,
        Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
  have he := bound N le_rfl
  rw [div_self hn.ne',show b * (N:ℝ) * (N+1:ℝ) / (2 * (N:ℝ)^2) =
    b * (1+1/N) / 2 by field_simp;ring] at he
  exact he

#print axioms XuGap.WardGram.RadialSlope
#print axioms XuGap.WardGram.radial_step
#print axioms XuGap.WardGram.radial_sum

end XuGap.WardGram
