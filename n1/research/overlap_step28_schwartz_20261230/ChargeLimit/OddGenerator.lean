import ChargeLimit.OddParallel
import ChargeLimit.ProjectionCost

/-! Extract an actual generating pair without a spectral condition.
The second word may be empty when every odd projection vanishes. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

theorem odd_generator (hn : ‖T.vacuum‖ = 1) (hs : AxialSpan (vacuumNumber (kinBase W)))
    (hz : AxialZeros (vacuumNumber (kinBase W))) :
    ∃ u : Word, CompactWord u ∧ (u = [] ∨ OddProduct u) ∧
      ∀ v, CompactWord v → OddProduct v → ∃ z : ℂ, projectedWord W v = z • projectedWord W u := by
  by_cases h : ∃ u : Word, CompactWord u ∧ OddProduct u ∧ projectedWord W u ≠ 0
  · obtain ⟨u,cu,hu,h⟩ := h
    obtain ⟨a,ha⟩ := odd_parallel W hn hs hz cu hu h cu hu
    have h0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact h ha
    refine ⟨u,cu,.inr hu,fun v cv hv => ?_⟩
    obtain ⟨b,hb⟩ := odd_parallel W hn hs hz cu hu h cv hv
    exact ⟨b/a,by rw [hb,ha,smul_smul,div_mul_cancel₀ b h0]⟩
  refine ⟨[],by simp [CompactWord],.inl rfl,fun v cv hv => ⟨0,?_⟩⟩
  rw [zero_smul]
  exact of_not_not fun h' => h ⟨v,cv,hv,h'⟩

theorem generates_of_projection {j : ℕ} {v : Fin j → Word} (hv : ∀ t, CompactWord (v t))
    (h : ∀ w, CompactWord w → ∃ a : Fin j → ℂ,
      projectedWord W w = ∑ i, a i • projectedWord W (v i)) :
    Generates (vacuumNumber (kinBase W)) v := by
  refine ⟨hv,fun w hw => ?_⟩
  obtain ⟨a,ha⟩ := h w hw
  refine ⟨a,(projection_zero W (compactSums.sub_mem (compact_ket hw)
    (compactSums.sum_mem fun i _ => compactSums.smul_mem _ (compact_ket (hv i))))).mpr ?_⟩
  simpa only [map_sub,map_smul,map_sum,evaluation_ket,sub_eq_zero,projectedWord] using ha

theorem axial_pair (hn : ‖T.vacuum‖ = 1) (hs : AxialSpan (vacuumNumber (kinBase W)))
    (hz : AxialZeros (vacuumNumber (kinBase W))) :
    ∃ u : Word, (u = [] ∨ OddProduct u) ∧ Generates (vacuumNumber (kinBase W)) ![[],u] := by
  obtain ⟨u,cu,hu,ha⟩ := odd_generator W hn hs hz
  let v : Fin 2 → Word := ![[],u]
  let A : (Fin 2 → ℂ) →ₗ[ℂ] Fixed W :=
    ∑ i, (LinearMap.proj i).smulRight (projectedWord W (v i))
  have he (a b : ℂ) : A ![a,b] = a • omega W + b • projectedWord W u := by
    simp only [A,Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,v,Matrix.cons_val_zero,Matrix.cons_val_one,projected_empty]
  have hm : A.range = ⊤ := by
    apply axial_dense W hs A.range.closed_of_finiteDimensional
    · exact ⟨![1,0],by rw [he,one_smul,zero_smul,add_zero]⟩
    intro w hw ho
    obtain ⟨z,hz'⟩ := ha w hw ho
    exact ⟨![0,z],by rw [he,zero_smul,zero_add,hz']⟩
  refine ⟨u,hu,generates_of_projection W (v:=v) ?_ ?_⟩
  · intro i
    fin_cases i
    · exact (show CompactWord [] by simp [CompactWord])
    exact cu
  intro w hw
  obtain ⟨a,hh⟩ := LinearMap.range_eq_top.mp hm (projectedWord W w)
  exact ⟨a,by simpa only [A,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply] using hh.symm⟩

end ChargeLimit.Vacua
