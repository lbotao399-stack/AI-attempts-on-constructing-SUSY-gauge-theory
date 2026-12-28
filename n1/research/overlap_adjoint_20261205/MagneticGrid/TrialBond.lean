import TrialDelay

/-!
# Gradient on the six known samples only
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site advance)
variable {n : ℕ} [NeZero n]

def bond (n : ℕ) [NeZero n] : Fields n →ₗ[ℂ] Fields n where
  toFun v := asSite.symm fun x =>
    fiberAct (seam (reference 0 n) (x,0)) (v (advance x 0)) - v x
  map_add' v w := by
    apply PiLp.ext
    intro x
    change fiberAct _ _ - _ = (_ - _) + (_ - _)
    rw [PiLp.add_apply,PiLp.add_apply,map_add]
    abel
  map_smul' c v := by
    apply PiLp.ext
    intro x
    change fiberAct _ _ - _ = c • (_ - _)
    rw [PiLp.smul_apply,PiLp.smul_apply,map_smul,smul_sub]

theorem trial_edge (l : Preferred) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], ‖bond n (sample n (preferred l))‖ ≤ C*(n:ℝ)⁻¹ := by
  have smooth := smooth_parallel (q:=1) (by decide) 0
    ((preferred_test l).1.of_le (by norm_num)) 0
  obtain ⟨C,hC,h⟩ := first_bound _ smooth
  refine ⟨C,hC,?_⟩
  intro n _
  have p (x : Site n) :
      ‖bond n (sample n (preferred l)) x‖ ≤ (n:ℝ)⁻¹^2*(C*(n:ℝ)⁻¹) := by
    have q := h _ (vertex_range x) _ (mesh_range n)
    rw [parallel_zero] at q
    change ‖fiberAct (seam (reference 0 n) (x,0))
      ((n:ℝ)⁻¹^2 • preferred l (vertex (advance x 0))) - (n:ℝ)⁻¹^2 • preferred l (vertex x)‖ ≤ _
    rw [act_real,vertex_read 0 (preferred_test l).2.1,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left q (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (p x) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Site n)=n^4 by simp [Site]; ring,Nat.cast_pow]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem trial_bonds :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ v ∈ trialPlus n, (n:ℝ)^2*bondEnergy (seam (reference 0 n)) v ≤ C^2*‖v‖^2 := by
  choose A a h using trial_edge
  obtain ⟨D,d⟩ := (Set.finite_range A).bddAbove
  obtain ⟨N,g⟩ := common_gram preferred_gram
  have pd := (a (.inl (0,0))).trans_le (d (Set.mem_range_self _))
  have hc : (0:ℝ) < Fintype.card Preferred := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N,4*Fintype.card Preferred*D,by positivity,?_⟩
  intro n _ ge v hv
  obtain ⟨r,hr,hs,t⟩ := g n ge
  have b := trial_operator t hr hs (bond n) (by positivity : 0 ≤ D*(n:ℝ)⁻¹)
    (fun j => (h j n).trans (mul_le_mul_of_nonneg_right (d (Set.mem_range_self j)) (by positivity)))
    v hv
  have e : bondEnergy (seam (reference 0 n)) v = ‖bond n v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [e,←mul_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ _
  refine (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)).trans_eq ?_
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.trial_edge
#print axioms XuGap.MagneticGrid.trial_bonds
