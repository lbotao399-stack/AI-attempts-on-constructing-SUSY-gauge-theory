import ActionDefect

/-! For each fixed pair of vectors the smeared matrix elements are
pointwise limits of continuous linear forms on Schwartz space. The
Banach-Steinhaus argument needs no norm bounds on the charge regulators. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T)

def smeared_matrix (l : Field) (ψ χ : T.domain) : 𝓢(Space,ℂ) →L[ℂ] ℂ :=
  let F (f : 𝓢(Space,ℂ)) := ⟪(ψ:T.H),T.field l f χ⟫_ℂ
  have hlin (z : ℂ) (f g : 𝓢(Space,ℂ)) : F (z • f + g) = z • F f + F g := by
    simp only [F,hw.linear,Submodule.coe_add,Submodule.coe_smul_of_tower,
      inner_add_right,inner_smul_right,smul_eq_mul]
  have hzero : F 0 = 0 := by
    have he := hlin 1 0 0
    simp only [one_smul,add_zero] at he
    exact add_left_cancel (show F 0 + F 0 = F 0 + 0 by rw [← he,add_zero])
  { toFun := F
    map_add' := fun f g => by simpa only [one_smul] using hlin 1 f g
    map_smul' := fun z f => by simpa only [add_zero,hzero,RingHom.id_apply] using hlin z f 0
    cont := hw.tempered l ψ χ }

include hw

theorem matrix_limit_continuous (l : Field) (ψ χ : ℕ → T.domain)
    {F : 𝓢(Space,ℂ) → ℂ}
    (h : ∀ f, Tendsto (fun n => ⟪(ψ n:T.H),T.field l f (χ n)⟫_ℂ) atTop (𝓝 (F f))) :
    Continuous F := by
  letI := schwartz_barrelled Space
  let L := fun n => hw.smeared_matrix l (ψ n) (χ n)
  have H : Tendsto (fun n f => L n f) atTop (𝓝 F) := tendsto_pi_nhds.mpr h
  exact (continuousLinearMapOfTendsto L H).continuous

variable {Q : Fin 2 → T.domain →ₗ[ℂ] T.H}
    {z y : ℂ} {h : ℕ → 𝓢(Space,ℂ)}
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (h n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))

include hq in
theorem charge_after_field_continuous (α : Fin 2) (l : Field) (ψ χ : T.domain) :
    Continuous fun f => ⟪(ψ:T.H),Q α (T.field l f χ)⟫_ℂ := by
  refine hw.matrix_limit_continuous l
    (fun n => T.conjugateReg z y (chargeConjugateProfile (h n)) α ψ) (fun _ => χ) ?_
  intro f
  exact (hq α ψ (T.field l f χ)).congr fun n =>
    (hw.conjugateCurrent_adjoint z y 3 (Fin.castAdd 2 α) (chargeConjugateProfile (h n))
      (h n) (fun x => by rw [chargeConjugateProfile_apply,star_star]) ψ (T.field l f χ)).symm

include hq in
theorem field_after_charge_continuous (α : Fin 2) (u : Bool) (ψ χ : T.domain) :
    Continuous fun f =>
      ⟪(T.field (.bilinear (!u)) (chargeConjugateProfile f) ψ:T.H),Q α χ⟫_ℂ := by
  refine hw.matrix_limit_continuous (.bilinear u) (fun _ => ψ)
    (fun n => T.currentReg z y (h n) α χ) ?_
  intro f
  exact (hq α (T.field (.bilinear (!u)) (chargeConjugateProfile f) ψ) χ).congr fun n =>
    hw.bilinear_adjoint u f _ (chargeConjugateProfile_apply f) ψ _

theorem bilinearFlux_continuous (w : ℂ) (α : Fin 2) (u : Bool) (ψ χ : T.domain) :
    Continuous fun f => ⟪(ψ:T.H),(T.bilinearFlux w α u f χ:T.H)⟫_ℂ := by
  simp_rw [QuantumTheory.bilinearFlux_inner]
  cases u
  · exact continuous_const
  · exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (hw.tempered _ ψ χ))

end
end Paper.IsWightman
