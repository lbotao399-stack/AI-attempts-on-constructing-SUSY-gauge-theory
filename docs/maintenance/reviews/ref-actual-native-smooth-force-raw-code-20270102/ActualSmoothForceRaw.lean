import ActualChargeLocal

set_option autoImplicit false
noncomputable section
namespace YM.WilsonStartup
open Function Filter Tensor RG Wilson Lattice Design Work
open scoped Topology ContDiff Matrix.Norms.Frobenius BigOperators Classical
variable {G : Gauge} {n : Side} (c : RG.Clip) (p : BudgetPoint)
variable (cs : G.El → ℝ)

def cutoffProduct (D : Support n) (V : Config G n) : ℂ :=
  ∏ q : Face (Per n), if ¬Disjoint (touched q) D then
    (cs (faceValue V q):ℂ) else 1

def smoothForceRaw (b : ℂ) (D : Support n) (V : Config G n) : ℂ :=
  if D ⊆ flags p.threshold V then
    Complex.exp (- b * (charge c p D V:ℂ)) * cutoffProduct cs D V
  else 0

lemma touches_inspected (D : Support n) (q : Face (Per n))
    (h : ¬Disjoint (touched q) D) : touched q ⊆ inspected D := by
  intro z hz
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,?_⟩)
  rw [if_neg (fun t => h t.symm)]
  exact hz

lemma cutoff_local (D : Support n) (hb : 12 ≤ p.B) :
    LocalOn (region p D) (cutoffProduct cs D (G:=G)) := by
  intro U V he
  unfold cutoffProduct
  refine Finset.prod_congr rfl (fun q _ => ?_)
  by_cases h : ¬Disjoint (touched q) D
  · rw [if_pos h,if_pos h]
    exact congrArg (fun a => (cs a:ℂ))
      (face_local q U V (agrees_mono he
        ((touches_inspected D q h).trans (inspected_inventory_subset p hb D))))
  · simp [h]

theorem smoothForceRaw_local (D : Support n) (b : ℂ)
    (h : Decent c p) (hb : 12 ≤ p.B) :
    LocalOn (region p D) (smoothForceRaw c p cs b D (G:=G)) := by
  intro U V he
  have hd := flags_agree p.threshold U V D
    (agrees_mono he (inspected_inventory_subset p hb D))
  have e : (D ⊆ flags p.threshold U) ↔ (D ⊆ flags p.threshold V) := by
    rw [← Finset.inter_eq_left,← Finset.inter_eq_left,hd]
  unfold smoothForceRaw
  rw [show (D ⊆ flags p.threshold U)=(D ⊆ flags p.threshold V) from propext e]
  rw [charge_local c p h hb D U V he,cutoff_local p cs D hb U V he]

lemma cutoff_norm (D : Support n) (V : Config G n)
    (hc : ∀ x, 0 ≤ cs x ∧ cs x ≤ 1) : ‖cutoffProduct cs D V‖ ≤ 1 := by
  unfold cutoffProduct
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun q _=>?_ )
  split_ifs
  · rw [Complex.norm_real,Real.norm_of_nonneg (hc _).1]
    exact (hc _).2
  · simp

theorem smoothForceRaw_bound (D : Support n) (b : ℂ) (V : Config G n)
    (h : Decent c p) (hb : 0 ≤ b.re) (hc : ∀ x,0 ≤ cs x ∧ cs x ≤ 1) :
    ‖smoothForceRaw c p cs b D V‖ ≤ Real.exp (-(b.re*gain p)*(D.card:ℝ)) := by
  unfold smoothForceRaw
  split_ifs with hd
  · rw [norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (cutoff_norm cs D V hc))
    rw [Complex.norm_exp,Real.exp_le_exp,Complex.neg_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have he := mul_le_mul_of_nonneg_left (charge_price c p h V D hd) hb
    nlinarith
  · rw [norm_zero]
    exact (Real.exp_pos _).le

#print axioms smoothForceRaw_local
#print axioms smoothForceRaw_bound
end YM.WilsonStartup
end
