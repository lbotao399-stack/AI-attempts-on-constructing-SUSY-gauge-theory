import TargetThinNull.Relative

/-! The projection onto the limiting subspace gives a linear inverse with a quantitative bound before taking any top component. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}

theorem recover [FiniteDimensional ℂ E] {R : E →ₗ[ℂ] H}
    (dim : Module.finrank ℂ H ≤ Module.finrank ℂ K)
    {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/2)
    (c : ∀ x ∈ K, ‖x - (R x : E)‖ ≤ ε * ‖x‖) :
    ∃ J : H ≃ₗ[ℂ] K, ∀ x : H, R (J x) = x ∧ ‖(J x : E) - x‖ ≤ 2 * ε * ‖x‖ := by
  have i := inject (lt_of_le_of_lt small (by norm_num)) c
  have rank := (LinearMap.finrank_le_finrank_of_injective i).antisymm dim
  let e := (R.comp K.subtype).linearEquivOfInjective i rank
  refine ⟨e.symm,fun x => ?_⟩
  have r : R (e.symm x) = x := e.apply_symm_apply x
  refine ⟨r,?_⟩
  have b := c _ (e.symm x).2
  rw [r] at b
  have y : ‖(e.symm x : E)‖ ≤ 2 * ‖x‖ := by
    have k := norm_sub_norm_le (e.symm x : E) (x : E)
    have l := b.trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    change ‖(e.symm x : E)‖ ≤ 2 * ‖(x : E)‖
    linarith
  exact b.trans ((mul_le_mul_of_nonneg_left y pos.le).trans_eq (by ring))

theorem lift [FiniteDimensional ℂ E] (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (h : IsCompl H K) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ q in atTop, ∃ J : H ≃ₗ[ℂ] Y q, ∀ x : H,
      H.projectionOnto K h (J x) = x ∧ ‖(J x : E) - x‖ ≤ ε * ‖x‖ := by
  have a : ∀ x ∈ H, (LinearMap.id - H.projection K h : E →ₗ[ℂ] E) x = 0 :=
    fun _ hx => sub_eq_zero.mpr (Submodule.projection_apply_of_mem_left h hx).symm
  have b := lt_min (half_pos pos) (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [relative test a b,dim] with q c d
  obtain ⟨J,g⟩ := recover (R := H.projectionOnto K h) d b (min_le_right _ _) c
  exact ⟨J,fun x => ⟨(g x).1,(g x).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [min_le_left (ε/2) (1/2 : ℝ)]) (norm_nonneg x))⟩⟩

end
end TargetThinNull

#print axioms TargetThinNull.recover
#print axioms TargetThinNull.lift
