import XuGap.ActualOriginalRowModelFromRaw

noncomputable section
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (F : ℕ → Module.End ℂ S.resolution.smooth)

omit [CompleteSpace H] in
theorem actualRawEq13_ofRowModel (hF : OriginalRowModel S e hp F) :
    ActualRawEq13 S e F hF.degree := by
  intro N
  obtain ⟨C,hC,h⟩:=hF.rows N
  refine ⟨C,hC,fun i j k v=>?_⟩
  rw [←actualOriginalRawWindow_native S e hp F hF.bounds j k i v]
  exact (nativeWindowData S e
    (actualOriginalNativeBlocks S e (fun n=>(hp n).le) F hF.bounds.1 hF.bounds.2) j k i).le_of_opNorm_le
      (h j k i) v

omit [CompleteSpace H] in
theorem actualRawEq13_const_smul (d : ℕ) (hF : ActualRawEq13 S e F d) (a : ℂ) :
    ActualRawEq13 S e (fun i=>a • F i) d := by
  intro N
  obtain ⟨C,hC,h⟩:=hF N
  refine ⟨‖a‖*C,by positivity,fun i j k v=>?_⟩
  simp only [LinearMap.smul_apply,Submodule.coe_smul,map_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left (h i j k v) (norm_nonneg a)).trans_eq ?_
  ring

#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_ofRowModel
#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_const_smul
end ActualUltraPreHilbert
end XuGap
