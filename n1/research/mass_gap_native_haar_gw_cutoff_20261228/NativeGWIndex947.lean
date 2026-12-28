import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
namespace XuGap.NativeGWIndex947
noncomputable section
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Exact half-overlap with Γ the reflection of plus spin and S the
reflection of the actual occupied subspace. -/
def nativeHalf (P F:Submodule ℂ E):E→ₗ[ℂ]E:=
  (1/2:ℂ) • (LinearMap.id+P.reflection.toLinearMap.comp F.reflection.toLinearMap)

theorem nativeHalf_ker_iff (P F:Submodule ℂ E) (v:E):
    nativeHalf P F v=0↔F.reflection v=-(P.reflection v):=by
  change (1/2:ℂ) • (v+P.reflection (F.reflection v))=0↔_
  rw [smul_eq_zero,or_iff_right (by norm_num : (1/2:ℂ)≠0)]
  constructor
  · intro h
    have he:P.reflection (F.reflection v)=-v:=by
      calc
        _=(v+P.reflection (F.reflection v))-v:=by abel
        _=_:=by rw [h,zero_sub]
    calc
      F.reflection v=P.reflection (P.reflection (F.reflection v)):=
        (P.reflection_involutive _).symm
      _=P.reflection (-v):=by rw [he]
      _=-(P.reflection v):=map_neg _ _
  · intro h
    rw [h,map_neg,P.reflection_involutive]
    exact add_neg_cancel v

theorem reflection_neg_iff (F:Submodule ℂ E) (v:E): F.reflection v=-v↔v∈Fᗮ:=by
  rw [←Fᗮ.reflection_eq_self_iff v,F.reflection_orthogonal_apply]
  constructor <;> intro h <;> simpa using congrArg Neg.neg h

theorem plus_kernel (P F:Submodule ℂ E):
    LinearMap.ker (nativeHalf P F) ⊓  P=P ⊓  Fᗮ:=by
  ext v
  simp only [Submodule.mem_inf,LinearMap.mem_ker,nativeHalf_ker_iff]
  constructor
  · rintro ⟨h,hp⟩
    rw [P.reflection_mem_subspace_eq_self hp] at h
    exact ⟨hp,(reflection_neg_iff F v).mp h⟩
  · rintro ⟨hp,hf⟩
    exact ⟨by rw [P.reflection_mem_subspace_eq_self hp];exact (reflection_neg_iff F v).mpr hf,hp⟩

theorem minus_kernel (P F:Submodule ℂ E):
    LinearMap.ker (nativeHalf P F) ⊓ Pᗮ=F ⊓ Pᗮ:=by
  ext v
  simp only [Submodule.mem_inf,LinearMap.mem_ker,nativeHalf_ker_iff]
  constructor
  · rintro ⟨h,hp⟩
    rw [(reflection_neg_iff P v).mpr hp,neg_neg] at h
    exact ⟨(F.reflection_eq_self_iff v).mp h,hp⟩
  · rintro ⟨hf,hp⟩
    rw [(reflection_neg_iff P v).mpr hp,neg_neg]
    exact ⟨(F.reflection_eq_self_iff v).mpr hf,hp⟩

/-- Actual Fredholm index finite rank-nullity in a common reference
lattice. This elementary identity uses the true occupied subspace
and its orthogonal complement; no inferred zero-mode count. -/
theorem chiral_kernel_index (P F:Submodule ℂ E):
    Module.finrank ℂ F+Module.finrank ℂ (LinearMap.ker (nativeHalf P F) ⊓ P :Submodule ℂ E)=
      Module.finrank ℂ P+Module.finrank ℂ (LinearMap.ker (nativeHalf P F) ⊓ Pᗮ :Submodule ℂ E):=by
  rw [plus_kernel,minus_kernel]
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq F Pᗮ
  have h2:=P.finrank_add_finrank_orthogonal
  have h3:=(F ⊔ Pᗮ).finrank_add_finrank_orthogonal
  rw [←Submodule.inf_orthogonal] at h3
  -- The second orthogonal complement is P; commute the inf to match.
  rw [P.orthogonal_orthogonal,inf_comm Fᗮ P] at h3
  omega

theorem positive_occupied_defect (P F:Submodule ℂ E) (k:ℕ)
    (hdef:Module.finrank ℂ F=Module.finrank ℂ P+k)
    (hplus:LinearMap.ker (nativeHalf P F) ⊓ P=⊥):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F) ⊓ Pᗮ:Submodule ℂ E)=k:=by
  have h:=chiral_kernel_index P F
  rw [hplus,finrank_bot,add_zero,hdef] at h
  omega

/-- Every exact zero mode decomposes into the actual plus/minus
zero modes. This is not an assumed spectral selection. -/
theorem full_kernel_split (P F:Submodule ℂ E):
    LinearMap.ker (nativeHalf P F)=(P ⊓ Fᗮ) ⊔ (F ⊓ Pᗮ):=by
  apply le_antisymm
  · intro v hv
    have h: F.reflection v=-(P.reflection v):=(nativeHalf_ker_iff P F v).mp (LinearMap.mem_ker.mp hv)
    let p:E:=P.orthogonalProjection v
    let q:E:=v-p
    have hrel:(F.orthogonalProjection v:E)+p=v:=by
      apply (smul_right_injective E (by norm_num:(2:ℂ)≠0))
      change (2:ℂ) • ((F.orthogonalProjection v:E)+p)=(2:ℂ) • v
      rw [smul_add]
      simp only [two_smul]
      rw [Submodule.reflection_apply,Submodule.reflection_apply] at h
      change 2 • (F.orthogonalProjection v:E)-v=-(2 • p-v) at h
      simp only [two_smul] at h
      calc
        _=((F.orthogonalProjection v:E)+(F.orthogonalProjection v:E)-v)+(p+p-v)+(v+v):=by abel
        _=_:=by rw [h];abel
    have hqF:(F.orthogonalProjection v:E)=q:=by
      unfold q
      calc
        _=((F.orthogonalProjection v:E)+p)-p:=by abel
        _=_:=by rw [hrel]
    have hpP:p∈P:=(P.orthogonalProjection v).property
    have hqP:q∈Pᗮ:=P.sub_orthogonalProjection_mem_orthogonal v
    have hqF':q∈F:=hqF ▸ (F.orthogonalProjection v).property
    have hpF:p∈Fᗮ:=by
      have hh:=F.sub_orthogonalProjection_mem_orthogonal v
      rw [hqF] at hh
      convert hh using 1; unfold q; abel
    exact Submodule.mem_sup.mpr ⟨p,⟨hpP,hpF⟩,q,⟨hqF',hqP⟩,by unfold q;abel⟩
  · apply sup_le
    · rw [←plus_kernel]
      exact inf_le_left
    · rw [←minus_kernel]
      exact inf_le_left

theorem total_kernel_when_plus_excluded (P F:Submodule ℂ E) (k:ℕ)
    (hdef:Module.finrank ℂ F=Module.finrank ℂ P+k)
    (hplus:LinearMap.ker (nativeHalf P F) ⊓ P=⊥):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))=k:=by
  rw [full_kernel_split,←plus_kernel,←minus_kernel,hplus,bot_sup_eq]
  exact positive_occupied_defect P F k hdef hplus

theorem negative_occupied_defect (P F:Submodule ℂ E) (k:ℕ)
    (hdef:Module.finrank ℂ P=Module.finrank ℂ F+k)
    (hminus:LinearMap.ker (nativeHalf P F) ⊓ Pᗮ=⊥):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F) ⊓ P:Submodule ℂ E)=k:=by
  have h:=chiral_kernel_index P F
  rw [hminus,finrank_bot,add_zero,hdef] at h
  omega

/-- Original Band(5) orientation: four plus zero modes and the
opposite chirality excluded when dim P_+ = dim F + 4. -/
theorem total_kernel_when_minus_excluded (P F:Submodule ℂ E) (k:ℕ)
    (hdef:Module.finrank ℂ P=Module.finrank ℂ F+k)
    (hminus:LinearMap.ker (nativeHalf P F) ⊓ Pᗮ=⊥):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))=k:=by
  rw [full_kernel_split,←plus_kernel,←minus_kernel,hminus,sup_bot_eq]
  exact negative_occupied_defect P F k hdef hminus

#print axioms XuGap.NativeGWIndex947.negative_occupied_defect
#print axioms XuGap.NativeGWIndex947.total_kernel_when_minus_excluded
#print axioms XuGap.NativeGWIndex947.full_kernel_split
#print axioms XuGap.NativeGWIndex947.total_kernel_when_plus_excluded
#print axioms XuGap.NativeGWIndex947.nativeHalf_ker_iff
#print axioms XuGap.NativeGWIndex947.reflection_neg_iff
#print axioms XuGap.NativeGWIndex947.plus_kernel
#print axioms XuGap.NativeGWIndex947.minus_kernel
#print axioms XuGap.NativeGWIndex947.chiral_kernel_index
#print axioms XuGap.NativeGWIndex947.positive_occupied_defect
end
end XuGap.NativeGWIndex947
