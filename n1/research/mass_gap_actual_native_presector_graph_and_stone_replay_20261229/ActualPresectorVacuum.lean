import XuGap.VacuumCut
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (G:Module.End ℂ S.resolution.smooth)
theorem actualPresector_ground_of_zero (h:IsTranslationGenerator S 0 G)
    (Ω:S.resolution.smooth) (hΩ:G Ω=0):
    S.cut 0 Ω=Ω:=by
  have hCut(n:ℕ):S.cut n Ω=S.cut 0 Ω:=by
    apply S.cut_kernel (Nat.cast_nonneg n)
    rw [←h.energy n (Nat.cast_nonneg n),hΩ]
    simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hCut n).symm))
    (S.cut_tendsto Ω)
theorem actualPresector_energy_zero_of_fixed (h:IsTranslationGenerator S 0 G)
    (Ω:S.resolution.smooth)
    (hf:∀ t:ℝ,S.U (t•coordinateAxis 0) Ω=Ω):G Ω=0:=by
  have hd:HasDerivAt (fun t:ℝ=>S.U (t•coordinateAxis 0) Ω) (0:H) 0:=
    (hasDerivAt_const (x:=(0:ℝ)) (c:=(Ω:H))).congr_of_eventuallyEq
      (Eventually.of_forall fun t=>hf t)
  have hEq:Complex.I • (G Ω:H)=0:=(h.derivative Ω).unique hd
  apply Subtype.ext
  exact (smul_eq_zero.mp hEq).resolve_left Complex.I_ne_zero
theorem actualPresector_ground_of_fixed (h:IsTranslationGenerator S 0 G)
    (Ω:S.resolution.smooth)
    (hf:∀ t:ℝ,S.U (t•coordinateAxis 0) Ω=Ω):S.cut 0 Ω=Ω:=
  actualPresector_ground_of_zero S G h Ω (actualPresector_energy_zero_of_fixed S G h Ω hf)
theorem actualPresector_unique_from_invariantSpan (Ω:H) (hΩ:‖Ω‖=1)
    (hInv:∀ v:H,(∀ x:Momentum,S.U (splitPosition x) v=v)→
      v∈Submodule.span ℂ ({Ω}:Set H))
    (v:H) (ho:⟪Ω,v⟫_ℂ=0) (hv:∀ x:Momentum,S.U (splitPosition x) v=v):
    v=0:=by
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp (hInv v hv)
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hΩ] at ho
  simp at ho
  simp [ho]
#print axioms XuGap.actualPresector_ground_of_zero
#print axioms XuGap.actualPresector_energy_zero_of_fixed
#print axioms XuGap.actualPresector_ground_of_fixed
#print axioms XuGap.actualPresector_unique_from_invariantSpan
end XuGap
