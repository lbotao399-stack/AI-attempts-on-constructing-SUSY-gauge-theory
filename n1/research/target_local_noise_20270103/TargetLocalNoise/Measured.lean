import TargetLocalNoise.Augment

/-! The same common periodic lift controls the field column and every tangent column. No new lift is selected at a derivative. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}

theorem pair_oscillation (hs : 0 ≤ s) (ho : Oscillation P T s) {z : E} (hz : ‖z‖ ≤ 1) :
    Oscillation P (liftPair (T z) T) (2*s) := by
  intro p
  obtain ⟨c,hc⟩ := ho (p.1 • z + p.2)
  refine ⟨c,fun a e he => ?_⟩
  rw [pair_apply,← T.map_smul,← T.map_add]
  refine (hc _ _ he).trans ?_
  have hp : ‖p.1 • z + p.2‖ ≤ 2*‖p‖ := by
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_snd_le p))
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (norm_fst_le p)
  exact (mul_le_mul_of_nonneg_left hp hs).trans_eq (by ring)

theorem pair_low (h : LocalLaw ρ P f T r s a) {z : E} (hz : ‖z‖ ≤ 1)
    {y : Frame N} {D : E →L[ℝ] Frame N} {d : ℝ} (ht : ‖T‖ ≤ r)
    (hy : ‖y - T z‖ ≤ d) (hd : ‖D - T‖ ≤ d)
    (hf : ∀ x ∈ segment ℝ 0 y, Outer (readField ρ f) x M)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (readField ρ f ∘ liftPair y D) (1,0)‖ ≤
      M * (2*(r+d))^3 + M * (2*s+2*d)^2 := by
  have ho := pair_oscillation h.nonneg h.osc hz
  have hF := hf _ (left_mem_segment _ _ _)
  have hh := slope h.law h.lift hF (mul_nonneg (by norm_num) h.nonneg)
    ho (pair_gap hy hd)
  have he := (T.le_opNorm z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ht)
  have hy' : ‖y‖ ≤ r+d := (norm_le_norm_sub_add y (T z)).trans
    ((add_le_add hy he).trans_eq (add_comm d r))
  have hd' : ‖D‖ ≤ r+d := (norm_le_norm_sub_add D T).trans
    ((add_le_add hd ht).trans_eq (add_comm d r))
  exact on_segment (F:=readField ρ f) (p:=((1:ℝ),(0:E))) (M:=M) (by simp) (pair_size hy' hd') (by simpa only [pair_end] using hf)
    (by simpa only [readField,ρ.at_zero] using h.vanishes)
    (first_zero h.law (hF.1.differentiableAt (by norm_num))) hh hk

end
end TargetLocalNoise

#print axioms TargetLocalNoise.pair_oscillation
#print axioms TargetLocalNoise.pair_low
