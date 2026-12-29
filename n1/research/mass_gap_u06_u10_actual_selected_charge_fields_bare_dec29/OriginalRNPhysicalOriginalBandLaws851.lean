import XuGap.OriginalRNPhysicalChargeRegister851
import XuGap.OriginalRNPhysicalMomentumAction851
import XuGap.ActualCommonRNSuperalgebra
namespace XuGap
noncomputable section
open scoped InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth) (r:EnergyCut (G.P 0) S.cut)
 (hGen:∀ j,IsTranslationGenerator S j (G.P j))
local notation "Q" => originalRNPhysicalChargeRegister851 S G r false
local notation "B" => originalRNPhysicalChargeRegister851 S G r true
local notation "P" => actualRNMomentumRegister S
/- On the original physical band the true charge register acts as the original G.
The generator cut is the original spectral read, not a fitted P. -/
omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCoreFix851 (b:Bool)(i:Fin 2)(k:ℕ)(v:H):
    originalRNPhysicalBandCore851 S k ((originalRNPhysicalChargeRegister851 S G r b i).col k v)=
      originalRNPhysicalChargeAct851 S G b i (originalRNPhysicalBandCore851 S k v):=by
  apply Subtype.ext
  change S.resolution.band k (originalRNPhysicalChargeCol851 S G r b i k v)=_
  rw [←ContinuousLinearMap.mul_apply,originalRNPhysicalChargeCol_diag851,if_pos rfl,
    originalRNPhysicalChargeCol_read851]
omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCol_comp851 (b d:Bool)(i j:Fin 2)(k:ℕ)(v:H):
    (originalRNPhysicalChargeRegister851 S G r b i).col k
      ((originalRNPhysicalChargeRegister851 S G r d j).col k v)=
      (originalRNPhysicalChargeAct851 S G b i
        (originalRNPhysicalChargeAct851 S G d j (originalRNPhysicalBandCore851 S k v)):H):=by
  change originalRNPhysicalChargeCol851 S G r b i k
      ((originalRNPhysicalChargeRegister851 S G r d j).col k v)=_
  rw [originalRNPhysicalChargeCol_read851,originalRNPhysicalChargeCoreFix851]

include r hGen in
omit [CompleteSpace H] in
theorem originalRNPhysicalMomentumCol_read851 (μ:Fin 4)(k:ℕ)(v:H):
    (P μ).col k v=(G.P μ (originalRNPhysicalBandCore851 S k v):H):=by
  change S.read (momentumSymbol μ ((k:ℝ)+1)) (S.resolution.band k v)=_
  rw [←actualPresectorGenerator_cut_action S G r μ (hGen μ) ((k:ℝ)+1) (by positivity)]
  congr 2
  apply Subtype.ext
  exact congrArg (fun E:H→L[ℂ]H=>E v) (originalRNPhysicalBandCutSupport851 S k)
include r hGen in
omit [CompleteSpace H] in
theorem originalRNPhysicalMomentumCoreFix851 (μ:Fin 4)(k:ℕ)(v:H):
    originalRNPhysicalBandCore851 S k ((P μ).col k v)=G.P μ (originalRNPhysicalBandCore851 S k v):=by
  apply Subtype.ext
  change S.resolution.band k (actualRNMomentumCol S μ k v)=_
  rw [←ContinuousLinearMap.mul_apply,actualRNMomentumCol_diagonal,if_pos rfl]
  exact originalRNPhysicalMomentumCol_read851 S G r hGen μ k v
include r hGen in
omit [CompleteSpace H] in
theorem originalRNPhysicalBispinorCol_read851 (i j:Fin 2)(k:ℕ)(v:H):
    actualRNChargeBispinorCol P i j k v=(bispinor G.P i j (originalRNPhysicalBandCore851 S k v):H):=by
  unfold actualRNChargeBispinorCol bispinor
  split_ifs <;> simp [originalRNPhysicalMomentumCol_read851 S G r hGen]
include r hGen in
omit [CompleteSpace H] in
theorem originalRNPhysicalOriginalBandLaws851:ActualRNChargeBandLaws P Q B where
  adj i j k u v:=by
    change ⟪originalRNPhysicalChargeCol851 S G r false i j (S.resolution.band j u),S.resolution.band k v⟫_ℂ=
      ⟪S.resolution.band j u,originalRNPhysicalChargeCol851 S G r true i k (S.resolution.band k v)⟫_ℂ
    rw [show originalRNPhysicalChargeCol851 S G r false i j (S.resolution.band j u)=originalRNPhysicalChargeCol851 S G r false i j u from
      congrArg (fun T:H→L[ℂ]H=>T u) (originalRNPhysicalChargeCol_right851 S G r false i j),
      show originalRNPhysicalChargeCol851 S G r true i k (S.resolution.band k v)=originalRNPhysicalChargeCol851 S G r true i k v from
      congrArg (fun T:H→L[ℂ]H=>T v) (originalRNPhysicalChargeCol_right851 S G r true i k),
      originalRNPhysicalChargeCol_read851,originalRNPhysicalChargeCol_read851]
    exact G.adj i (originalRNPhysicalBandCore851 S j u) (originalRNPhysicalBandCore851 S k v)
  mixed i j k v:=by
    rw [originalRNPhysicalChargeCol_comp851,originalRNPhysicalChargeCol_comp851,originalRNPhysicalBispinorCol_read851 S G r hGen]
    change (G.Q i (G.bar j (originalRNPhysicalBandCore851 S k (S.resolution.band k v))):H)+
      (G.bar j (G.Q i (originalRNPhysicalBandCore851 S k (S.resolution.band k v))):H)=_
    have he:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (originalRNPhysicalBandCore851 S k (S.resolution.band k v)):H)) (G.mixed i j)
    simpa [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul] using he
  qq i j k v:=by
    rw [originalRNPhysicalChargeCol_comp851,originalRNPhysicalChargeCol_comp851]
    have he:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (originalRNPhysicalBandCore851 S k (S.resolution.band k v)):H)) (G.qq i j)
    simpa [originalRNPhysicalChargeAct851,LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,LinearMap.zero_apply,Submodule.coe_zero] using he
  bb i j k v:=by
    rw [originalRNPhysicalChargeCol_comp851,originalRNPhysicalChargeCol_comp851]
    have he:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (originalRNPhysicalBandCore851 S k (S.resolution.band k v)):H)) (G.bb i j)
    simpa [originalRNPhysicalChargeAct851,LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,LinearMap.zero_apply,Submodule.coe_zero] using he
  commQ μ i k v:=by
    rw [originalRNPhysicalMomentumCol_read851 S G r hGen,originalRNPhysicalChargeCoreFix851]
    change _=originalRNPhysicalChargeCol851 S G r false i k ((P μ).col k (S.resolution.band k v))
    rw [originalRNPhysicalChargeCol_read851,originalRNPhysicalMomentumCoreFix851 S G r hGen]
    exact congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (originalRNPhysicalBandCore851 S k (S.resolution.band k v)):H)) (G.commQ μ i)
  commB μ i k v:=by
    rw [originalRNPhysicalMomentumCol_read851 S G r hGen,originalRNPhysicalChargeCoreFix851]
    change _=originalRNPhysicalChargeCol851 S G r true i k ((P μ).col k (S.resolution.band k v))
    rw [originalRNPhysicalChargeCol_read851,originalRNPhysicalMomentumCoreFix851 S G r hGen]
    exact congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (originalRNPhysicalBandCore851 S k (S.resolution.band k v)):H)) (G.commBar μ i)
#print axioms originalRNPhysicalChargeCoreFix851
#print axioms originalRNPhysicalChargeCol_comp851
#print axioms originalRNPhysicalMomentumCol_read851
#print axioms originalRNPhysicalMomentumCoreFix851
#print axioms originalRNPhysicalBispinorCol_read851
#print axioms originalRNPhysicalOriginalBandLaws851
end
end XuGap
