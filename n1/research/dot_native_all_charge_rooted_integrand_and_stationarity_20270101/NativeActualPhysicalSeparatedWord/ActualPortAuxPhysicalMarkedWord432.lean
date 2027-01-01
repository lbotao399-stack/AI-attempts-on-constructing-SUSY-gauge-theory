import ActualPortAuxSeparatedSpan432
import ActualPortMarkedAuxCore432
import ActualPortMarkedBilinearLiteral432

/-! Literal target-light separated marked field word under one auxiliary
Gaussian. No product of normalized expectations is used. The only
abstract input is the exact original Gaussian integration-by-parts
equation, later bound to Paper.Bilinear. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}
variable [LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

def actualPortAuxRawLocal432 (V:TargetNativeGaugeField (N*2))(x:Site N):ActualPortFieldLight432→AuxG432 N
  | .bilinear u=>actualPortAuxRawBilinear432 x u
  | .strength ρ σ α=>∑ a:Fin 3,actualPortTargetStrengthLight432 V x ρ σ a • actualPortAuxSigmaNativeCore432 (x,α,a)

def actualPortAuxLambdaLocal432 (V:TargetNativeGaugeField (N*2))(x:Site N):ActualPortFieldLight432→AuxG432 N
  | .bilinear u=>actualPortAuxCorrectedBilinear432 x u
  | .strength ρ σ α=>∑ a:Fin 3,actualPortTargetStrengthLight432 V x ρ σ a • actualPortGrassGen432 (Sum.inr (x,α,a))

theorem actualPortAuxGenAwayNative432 (x y:Site N)(h:x≠y)(α:Fin 4)(a:Fin 3):
    actualPortGrassGen432 (Sum.inl (y,α,a))∈actualPortAuxAwaySpanNative432 x ∧
    actualPortGrassGen432 (Sum.inr (y,α,a))∈actualPortAuxAwaySpanNative432 x := by
  constructor <;> rw [←actualPortAuxWordSingle432]
  · apply actualPortAuxAwayWordNative432
    intro k hk hm
    have he:=List.mem_singleton.mp hm
    exact h (hk.symm.trans (congrArg Prod.fst (Sum.inl.inj he)))
  · apply actualPortAuxAwayWordNative432
    intro k hk hm
    simp at hm

theorem actualPortAuxSigmaAwayNative432 (x y:Site N)(h:x≠y)(α:Fin 4)(a:Fin 3):
    actualPortAuxSigmaNativeCore432 (y,α,a)∈actualPortAuxAwaySpanNative432 x :=
  Submodule.add_mem _ (actualPortAuxGenAwayNative432 x y h α a).1 (actualPortAuxGenAwayNative432 x y h α a).2

theorem actualPortAuxRawLocalAway432 (V:TargetNativeGaugeField (N*2))(x y:Site N)(h:x≠y)(l:ActualPortFieldLight432):
    actualPortAuxRawLocal432 V y l∈actualPortAuxAwaySpanNative432 x := by
  cases l with
  | bilinear u=>
    unfold actualPortAuxRawLocal432 actualPortAuxRawBilinear432
    exact Submodule.sum_mem _ fun α _=>Submodule.sum_mem _ fun β _=>Submodule.sum_mem _ fun a _=>
      Submodule.smul_mem _ _ (actualPortAuxAwayMulNative432 x _ _
        (actualPortAuxSigmaAwayNative432 x y h α a) (actualPortAuxSigmaAwayNative432 x y h β a))
  | strength ρ σ α=>
    unfold actualPortAuxRawLocal432
    exact Submodule.sum_mem _ fun a _=>Submodule.smul_mem _ _ (actualPortAuxSigmaAwayNative432 x y h α a)

theorem actualPortAuxLambdaLocalAway432 (V:TargetNativeGaugeField (N*2))(x y:Site N)(h:x≠y)(l:ActualPortFieldLight432):
    actualPortAuxLambdaLocal432 V y l∈actualPortAuxAwaySpanNative432 x := by
  cases l with
  | bilinear u=>
    unfold actualPortAuxLambdaLocal432 actualPortAuxCorrectedBilinear432
    apply Submodule.sub_mem
    · exact Submodule.sum_mem _ fun α _=>Submodule.sum_mem _ fun β _=>Submodule.sum_mem _ fun a _=>
        Submodule.smul_mem _ _ (actualPortAuxAwayMulNative432 x _ _
          (actualPortAuxGenAwayNative432 x y h α a).2 (actualPortAuxGenAwayNative432 x y h β a).2)
    · rw [←Nat.cast_smul_eq_nsmul ℂ]
      exact Submodule.smul_mem _ _ (actualPortAuxAwayOneNative432 x)
  | strength ρ σ α=>
    unfold actualPortAuxLambdaLocal432
    exact Submodule.sum_mem _ fun a _=>Submodule.smul_mem _ _ (actualPortAuxGenAwayNative432 x y h α a).2

theorem actualPortAuxLocalReplace432 (B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432)
    (L R:AuxG432 N)(hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxRawLocal432 V x l*R)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxLambdaLocal432 V x l*R) := by
  apply actualPortAuxSpanReplaceNative432 x _ _ _ _ _ L R hL hR
  intro a b h
  cases l with
  | bilinear u=>
    exact actualPortAuxPhysicalBilinear432 B hparts x u a b h
  | strength ρ σ α=>
    unfold actualPortAuxRawLocal432 actualPortAuxLambdaLocal432
    simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432]
    apply Finset.sum_congr rfl
    intro c hc
    rw [actualPortAuxSigmaInsideNativeCore432 _ _ (actualPortAuxPhysicalSkew432 N)
      (by
        ext i j
        have ht:=congrFun (congrFun (actualPortAuxPhysicalSquare432 N) i) j
        by_cases hij:i=j
        · subst j; simpa only [Matrix.neg_apply,Matrix.one_apply,if_pos rfl] using ht
        · simpa only [Matrix.neg_apply,Matrix.one_apply,if_neg hij] using ht
      ) hparts (x,α,c) a b (actualPortAuxPhysicalRow432 x a b h (x,α,c) rfl)]

theorem actualPortAuxLambdaLocalLiteral432 (V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
      (actualPortLocalTargetField432 V x l)=actualPortAuxLambdaLocal432 V x l := by
  cases l with
  | bilinear u=>
    change ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
      (actualPortMarkedBilinearLight432 N x (actualPortBilinearSpin432 u) 1)=
        actualPortAuxCorrectedBilinear432 x u
    rw [actualPortMarkedBilinearLiteral432]
    unfold actualPortAuxCorrectedBilinear432
    simp only [map_sub,map_nsmul,map_one,map_sum,map_smul,map_mul,actualPortLambdaMapGen432,
      Matrix.one_apply,mul_ite,ite_mul,one_mul,mul_one,mul_zero,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
  | strength ρ σ α=>
    simp only [actualPortLocalTargetField432,actualPortAuxLambdaLocal432,map_sum,map_smul,actualPortLambdaMapGen432]

def actualPortAuxRawMixed432 (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (x:Site N)(l:ActualPortFieldLight432):AuxG432 N :=
  ∑ m,Z l m • actualPortAuxRawLocal432 V x m

def actualPortAuxLambdaMixed432 (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (x:Site N)(l:ActualPortFieldLight432):AuxG432 N :=
  ∑ m,Z l m • actualPortAuxLambdaLocal432 V x m

theorem actualPortAuxMixedAway432 (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (x y:Site N)(h:x≠y)(l:ActualPortFieldLight432):
    actualPortAuxRawMixed432 V Z y l∈actualPortAuxAwaySpanNative432 x ∧
    actualPortAuxLambdaMixed432 V Z y l∈actualPortAuxAwaySpanNative432 x := by
  constructor
  · exact Submodule.sum_mem _ fun m _=>Submodule.smul_mem _ _ (actualPortAuxRawLocalAway432 V x y h m)
  · exact Submodule.sum_mem _ fun m _=>Submodule.smul_mem _ _ (actualPortAuxLambdaLocalAway432 V x y h m)

theorem actualPortAuxMixedLocalReplace432 (B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (x:Site N)(l:ActualPortFieldLight432)(L R:AuxG432 N)
    (hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxRawMixed432 V Z x l*R)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxLambdaMixed432 V Z x l*R) := by
  unfold actualPortAuxRawMixed432 actualPortAuxLambdaMixed432
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432]
  apply Finset.sum_congr rfl
  intro m hm
  rw [actualPortAuxLocalReplace432 B hparts V x m L R hL hR]

theorem actualPortAuxLambdaWholeLiteral432 (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
      (actualPortTargetWord432 V Z w)=
    (w.map fun e=>actualPortAuxLambdaMixed432 V Z e.1 e.2).prod := by
  unfold actualPortTargetWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,map_sum,map_smul,
      actualPortAuxLambdaLocalLiteral432,actualPortAuxLambdaMixed432,ih]

theorem actualPortAuxSeparatedPhysicalWord432 (B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      ((w.map fun e=>actualPortAuxRawMixed432 V Z e.1 e.2).prod)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
        (actualPortTargetWord432 V Z w)) := by
  rw [actualPortAuxLambdaWholeLiteral432]
  let f : Site N×ActualPortFieldLight432→Site N×AuxG432 N×AuxG432 N := fun e=>
    (e.1,actualPortAuxRawMixed432 V Z e.1 e.2,actualPortAuxLambdaMixed432 V Z e.1 e.2)
  have hn:((w.map f).map Prod.fst).Nodup:=by simpa [List.map_map,f,Function.comp_def] using hw
  have hl:∀ e∈w.map f,∀ L R:AuxG432 N,
      L∈actualPortAuxAwaySpanNative432 e.1→R∈actualPortAuxAwaySpanNative432 e.1→
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.1*R)=
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*e.2.2*R):=by
    intro e he;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp he
    exact actualPortAuxMixedLocalReplace432 B hparts V Z g.1 g.2
  have hc:∀ e∈w.map f,∀ g∈w.map f,e.1≠g.1→
      g.2.1∈actualPortAuxAwaySpanNative432 e.1 ∧ g.2.2∈actualPortAuxAwaySpanNative432 e.1:=by
    intro e he g hg hne
    obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
    obtain ⟨g',hg',rfl⟩:=List.mem_map.mp hg
    exact actualPortAuxMixedAway432 V Z e'.1 g'.1 hne g'.2
  have h:=actualPortAuxWholeSeparatedNative432 (actualPortAuxPhysicalCharge432 N) B (w.map f) hn hl hc 1
    (fun e _=>actualPortAuxAwayOneNative432 e.1)
  simpa [actualPortAuxRawProductNative432,actualPortAuxCorrectedProductNative432,List.map_map,f,Function.comp_def] using h

end
end Paper
#print axioms Paper.actualPortAuxLocalReplace432
#print axioms Paper.actualPortAuxLambdaLocalLiteral432

#print axioms Paper.actualPortAuxSeparatedPhysicalWord432
