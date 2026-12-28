import XuGap.ChiralModes
import XuGap.ModeSaturation
import XuGap.ActualD01OriginalTwoSource
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01SingularOpposite
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2SpinReality ActualD01NativeInverse
open ActualD01SpectralProjection ActualD01OriginalTwoSource XuGap.OriginalMeasure
variable (r:ActualU1FiniteRegulator) (U:r.gaugeConfig)
theorem kernel_chiral_invariant (h:gaugeDensity r.beta U≠0) (v:r.slots→ℂ)
    (hv:r.actualD U*ᵥ v=0):r.actualD U*ᵥ (chir*ᵥ v)=0 := by
  have hd:overlap U*ᵥ v=0:=by simpa [fixed_massless_literal] using hv
  have hh:=congrArg (fun A:Op r.geometry.n=>A*ᵥ v) (actual_overlap_GW r.beta U h)
  simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,hd,Matrix.mulVec_zero,zero_add,add_zero] at hh
  simpa [fixed_massless_literal] using hh
theorem singular_some_chiral_mode (h:gaugeDensity r.beta U≠0) (hn:¬ IsUnit (r.actualD U)):
    plusModes r U≠⊥ ∨ minusModes r U≠⊥ := by
  have hker:LinearMap.ker (r.actualD U).mulVecLin≠⊥ := by
    intro hk
    apply hn
    apply Matrix.mulVec_injective_iff_isUnit.mp
    exact LinearMap.ker_eq_bot.mp hk
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hD:r.actualD U*ᵥ v=0:=hv
  have hDv:=kernel_chiral_invariant r U h v hD
  let w:=v+chir*ᵥ v
  let z:=v-chir*ᵥ v
  have hwD:r.actualD U*ᵥ w=0:=by simp [w,Matrix.mulVec_add,hD,hDv]
  have hzD:r.actualD U*ᵥ z=0:=by simp [z,Matrix.mulVec_sub,hD,hDv]
  have hwC:chir*ᵥ w=w:=by simp [w,Matrix.mulVec_add,Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec,add_comm]
  have hzC:chir*ᵥ z= -z:=by simp [z,Matrix.mulVec_sub,Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec,neg_sub]
  by_cases hw:w=0
  · right
    have hz:z≠0:=by
      intro hz
      have hh:v+v=0:=by
        calc
          _=w+z:=by dsimp [w,z]; abel
          _=0:=by rw [hw,hz,zero_add]
      have hzero:(2:ℂ) • v=0:=by simpa [two_smul] using hh
      exact hv0 ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    intro hb
    have hmem:z∈minusModes r U := by
      unfold minusModes
      simp [Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,hzD,Matrix.add_mulVec,Matrix.one_mulVec,hzC]
    rw [hb,Submodule.mem_bot] at hmem
    exact hz hmem
  · left
    intro hb
    have hmem:w∈plusModes r U := by
      unfold plusModes
      simp [Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,hwD,Matrix.sub_mulVec,Matrix.one_mulVec,hwC]
    rw [hb,Submodule.mem_bot] at hmem
    exact hw hmem
theorem chiral_mode_dim_at_least_two (S:Submodule ℂ (r.slots→ℂ))
    (he:Even (Module.finrank ℂ S)) (hn:S≠⊥):
    2≤Module.finrank ℂ S := by
  have hpos:0<Module.finrank ℂ S:=by
    by_contra! h0
    exact hn (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨k,hk⟩:=he
  omega
theorem row_kernel_in_chiral_subspace (S:Submodule ℂ (r.slots→ℂ))
    (hS:2≤Module.finrank ℂ S) (f:r.slots→ℂ):
    ∃ v:r.slots→ℂ,v∈S ∧ v≠0 ∧ v ⬝ᵥ f=0 := by
  let B:S→ₗ[ℂ]ℂ := {
    toFun:=fun v=>v.val⬝ᵥ f
    map_add':=fun x y=>add_dotProduct _ _ _
    map_smul':=fun a x=>smul_dotProduct _ _ _ }
  have hB:LinearMap.ker B≠⊥:=by
    intro hb
    have hle:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hb)
    simp at hle
    omega
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hB
  exact ⟨v.val,v.property,fun he=>hv0 (Subtype.ext he),hv⟩
theorem opposite_mode_dot_zero (f z:r.slots→ℂ) (s:ℂ)
    (hs:s=1∨s= -1) (hf:f ᵥ*chir=s • f) (hz:chir*ᵥ z= -s • z):
    z ⬝ᵥ f=0 := by
  have hh:f ⬝ᵥ (chir*ᵥ z)=(f ᵥ*chir)⬝ᵥ z:=Matrix.dotProduct_mulVec f _ z
  rw [hf,hz,dotProduct_smul,smul_dotProduct] at hh
  rw [dotProduct_comm]
  rcases hs with rfl|rfl
  · simp at hh; linear_combination -hh/2
  · simp at hh; linear_combination hh/2
theorem singular_opposite_original_word_zero (h:gaugeDensity r.beta U≠0)
    (hn:¬IsUnit (r.actualD U)) (u v:r.slots→ℂ)
    (hu:u ᵥ*chir=u) (hv:v ᵥ*chir= -v):
    fieldWord U masslessTuning 2 ![u,v]=0 := by
  by_contra hw
  have hdetect:seesModes r U ![u,v]:=(necessary_modes r U h _ hw).2
  rcases singular_some_chiral_mode r U h hn with hp|hm
  · have hdim:=chiral_mode_dim_at_least_two r _ (plus_even r U h) hp
    obtain ⟨z,hz,hz0,hzu⟩:=row_kernel_in_chiral_subspace r _ hdim u
    have hzD:r.actualD U*ᵥ z=0:=hz.1
    have hzC:chir*ᵥ z=z:=by
      have ht:(1-chir)*ᵥ z=0:=hz.2
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at ht
      exact ht.symm
    have hzv:z ⬝ᵥ v=0:=opposite_mode_dot_zero r v z (-1) (Or.inr rfl) (by simpa using hv) (by simpa using hzC)
    exact hz0 (hdetect z hzD (fun j=>by fin_cases j <;> simp [hzu,hzv]))
  · have hdim:=chiral_mode_dim_at_least_two r _ (minus_even r U h) hm
    obtain ⟨z,hz,hz0,hzv⟩:=row_kernel_in_chiral_subspace r _ hdim v
    have hzD:r.actualD U*ᵥ z=0:=hz.1
    have hzC:chir*ᵥ z= -z:=by
      have ht:(1+chir)*ᵥ z=0:=hz.2
      rw [Matrix.add_mulVec,Matrix.one_mulVec,add_comm,←eq_neg_iff_add_eq_zero] at ht
      exact ht
    have hzu:z ⬝ᵥ u=0:=opposite_mode_dot_zero r u z 1 (Or.inl rfl) (by simpa using hu) (by simpa using hzC)
    exact hz0 (hdetect z hzD (fun j=>by fin_cases j <;> simp [hzu,hzv]))
#print axioms kernel_chiral_invariant
#print axioms singular_some_chiral_mode
#print axioms chiral_mode_dim_at_least_two
#print axioms row_kernel_in_chiral_subspace
#print axioms opposite_mode_dot_zero
#print axioms singular_opposite_original_word_zero
end
end XuGap.ActualD01SingularOpposite
