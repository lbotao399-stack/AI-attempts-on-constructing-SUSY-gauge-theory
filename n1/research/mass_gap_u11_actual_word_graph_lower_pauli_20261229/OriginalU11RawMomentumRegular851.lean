import XuGap.OriginalU11RawEnergyRegular851
import XuGap.OriginalU11RawEnergyWeakRead851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (L:V→ₗ[ℂ]S.resolution.smooth)

theorem originalRawRegAdd851 {A B:Module.End ℂ V}
    (hA:OriginalRawWordRegular851 S L A) (hB:OriginalRawWordRegular851 S L B):
    OriginalRawWordRegular851 S L (A+B) := by
  intro m
  obtain ⟨k,C,hC,hAk⟩:=hA m
  obtain ⟨l,D,hD,hBl⟩:=hB m
  refine ⟨max k l,C+D,add_nonneg hC hD,fun w=>?_⟩
  rw [LinearMap.add_apply,map_add]
  have h1 := (hAk w).trans (mul_le_mul_of_nonneg_left
    (S.resolution.pieces.mono (le_max_left k l) (L w)) hC)
  have h2 := (hBl w).trans (mul_le_mul_of_nonneg_left
    (S.resolution.pieces.mono (le_max_right k l) (L w)) hD)
  exact (map_add_le_add (S.resolution.pieces.p m) _ _).trans (by linarith)

theorem originalRawRegMul851 {A B:Module.End ℂ V}
    (hA:OriginalRawWordRegular851 S L A) (hB:OriginalRawWordRegular851 S L B):
    OriginalRawWordRegular851 S L (A*B) := by
  intro m
  obtain ⟨k,C,hC,hAk⟩:=hA m
  obtain ⟨l,D,hD,hBl⟩:=hB k
  refine ⟨l,C*D,mul_nonneg hC hD,fun w=>?_⟩
  rw [Module.End.mul_apply]
  exact (hAk (B w)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hBl w) hC)

theorem originalRawRegSmul851 {A:Module.End ℂ V}
    (hA:OriginalRawWordRegular851 S L A) (z:ℂ):
    OriginalRawWordRegular851 S L (z•A) := by
  intro m
  obtain ⟨k,C,hC,hAk⟩:=hA m
  refine ⟨k,‖z‖*C,mul_nonneg (norm_nonneg _) hC,fun w=>?_⟩
  rw [LinearMap.smul_apply,map_smul,map_smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hAk w) (norm_nonneg _)

theorem originalRawRegCongr851 {A B:Module.End ℂ V}
    (h:∀ w,L (A w)=L (B w)) (hB:OriginalRawWordRegular851 S L B):
    OriginalRawWordRegular851 S L A := by
  intro m
  obtain ⟨k,C,hC,hBk⟩:=hB m
  exact ⟨k,C,hC,fun w=>by rw [h]; exact hBk w⟩

variable (P:Fin 4→Module.End ℂ V) (Q B:Fin 2→Module.End ℂ V)
def originalRawMixedOp851 (i j:Fin 2):Module.End ℂ V := Q i*B j+B j*Q i

theorem originalRawMomentumFromCharges851
    (hMix:∀ i j w,L (Q i (B j w)+B j (Q i w))=(2:ℂ)•L (originalRawWordBispinor851 P i j w))
    (hQ:∀ i,OriginalRawWordRegular851 S L (Q i))
    (hB:∀ i,OriginalRawWordRegular851 S L (B i)) (j:Fin 4):
    OriginalRawWordRegular851 S L (P j) := by
  let M := originalRawMixedOp851 Q B
  have hM (i k:Fin 2):OriginalRawWordRegular851 S L (M i k) :=
    originalRawRegAdd851 S L (originalRawRegMul851 S L (hQ i) (hB k))
      (originalRawRegMul851 S L (hB k) (hQ i))
  have hRead (i k:Fin 2) (w:V):L (M i k w)=(2:ℂ)•L (originalRawWordBispinor851 P i k w) := by
    simpa [M,originalRawMixedOp851,LinearMap.add_apply,Module.End.mul_apply] using hMix i k w
  have hp : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hp with rfl|rfl|rfl|rfl
  · refine originalRawRegCongr851 S L (B:=(1/4:ℂ)•(M 0 0+M 1 1)) ?_
      (originalRawRegSmul851 S L (originalRawRegAdd851 S L (hM 0 0) (hM 1 1)) _)
    intro w
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hRead]
    simp [originalRawWordBispinor851,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub]
    module
  · refine originalRawRegCongr851 S L (B:=(1/4:ℂ)•(M 0 1+M 1 0)) ?_
      (originalRawRegSmul851 S L (originalRawRegAdd851 S L (hM 0 1) (hM 1 0)) _)
    intro w
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hRead]
    simp [originalRawWordBispinor851,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
    module
  · refine originalRawRegCongr851 S L (B:=(Complex.I/4:ℂ)•(M 0 1+(-1:ℂ)•M 1 0)) ?_
      (originalRawRegSmul851 S L (originalRawRegAdd851 S L (hM 0 1)
        (originalRawRegSmul851 S L (hM 1 0) _)) _)
    intro w
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hRead]
    simp [originalRawWordBispinor851,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
    match_scalars <;> ring_nf; simp [Complex.I_sq]
  · refine originalRawRegCongr851 S L (B:=(1/4:ℂ)•(M 0 0+(-1:ℂ)•M 1 1)) ?_
      (originalRawRegSmul851 S L (originalRawRegAdd851 S L (hM 0 0)
        (originalRawRegSmul851 S L (hM 1 1) _)) _)
    intro w
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hRead]
    simp [originalRawWordBispinor851,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub]
    module

#print axioms originalRawRegAdd851
#print axioms originalRawRegMul851
#print axioms originalRawRegSmul851
#print axioms originalRawRegCongr851
#print axioms originalRawMomentumFromCharges851
end
end XuGap.NativeSchwartz
