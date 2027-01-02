import ActualPortTargetWholeAdditiveContact432
import ActualPortAuxWholeContactSupport432
import ActualPortTargetNegativePackedMassIntegralAccessor432
import ActualPortAuxCenteredAdditiveOrdinary432
/-! Whole original physical source (arbitrary exterior polynomial) to
literal additive heat integral. Same mass term in EMPTY and marked
carrier, same fixed nonzero auxiliary charge and copy-swap determinant.
Only fixed constants cancel. Normalized totalized division, no
interacting nonzero or fitted comparison. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)):=LinearOrder.toDecidableEq
theorem actualPortAuxWholeContactOne432(A:Op (Tx N (Fin 3)))
    (hA:actualPortBerezinLight432 (actualPortGrassGaussian432 A)≠0):
    actualPortAuxWholeContactPoly432 A (1:actualPortGrass432 (Tx N (Fin 3)))=1:=by
  change actualPortAuxWholeContactLinear432 A 1=1
  nth_rw 1 [←actualPortContactBasisEmpty432]
  rw [actualPortAuxWholeContactBasis432]
  have h:actualPortContactBasisWord432 (∅:Finset (Tx N (Fin 3)))=[]:=by
    apply List.eq_nil_iff_length_eq_zero.mpr
    simp [actualPortContactBasisWord432]
  rw [h]
  simp [actualPortCenteredContactMap432,actualPortCenteredSplitExpand432,actualPortCenteredContactTerm432,
    actualPortGrassWord432,hA]
theorem actualPortPhysicalWholeContactOne432(a:ℂ):
    actualPortPhysicalWholeContact432 (N:=N) a 1=1:=by
  unfold actualPortPhysicalWholeContact432
  have h:actualPortBerezinLight432 (actualPortGrassGaussian432 (-spin N (Fin 3) actualPortTargetChargeLight432))≠0:=actualPortAuxNegativePhysicalReference432
  rw [actualPortAuxWholeContactOne432 _ h,map_one]

theorem actualPortTargetCenteredWholeRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(a:ℂ)
    (ha:a≠0)(hq:a*a*(1-((mu/(1+mu):ℝ):ℂ))=1)(hmu: -1<mu)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativeCenteredPREHeatIntegral432 β rCut d u (mu/(1+mu):ℝ) O/
      actualPortNativeCenteredPREHeatIntegral432 β rCut d u (mu/(1+mu):ℝ) (fun _=>1)=
    actualPortTargetWholeAdditiveHeatIntegral432 β rCut d u mu (fun U=>actualPortPhysicalWholeContact432 a (O U))/
      actualPortTargetWholeAdditiveHeatIntegral432 β rCut d u mu (fun _=>1):=by
  have hc:=actualPortTargetWholeCenteredContactIntegral432 β rCut d u mu a ha hq hmu O
  have h0:=actualPortTargetWholeCenteredContactIntegral432 β rCut d u mu a ha hq hmu (fun _=>1)
  dsimp only at hc h0
  simp_rw [actualPortPhysicalWholeContactOne432] at h0
  rw [←mul_div_mul_left _ _ (actualPortAuxCopySwapDet432 (n:=Tx N (Fin 3))),hc,h0]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (actualPortAuxBzBlockTopNonzero432 (n:=Tx N (Fin 3)))
    (actualPortAuxNegativePhysicalReference432 (N:=N))) (inv_ne_zero (pow_ne_zero _ ha)))

theorem actualPortTargetNegativePackedWholeContactRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    let a:ℂ:=(Real.sqrt (1+mu):ℝ)
    let r:ℂ:=(mu/(1+mu):ℝ)
    actualPortTargetNegativePackedMassIntegralAccessor432 β rCut d u r O/
      actualPortTargetNegativePackedMassIntegralAccessor432 β rCut d u r (fun _=>1)=
    actualPortTargetWholeAdditiveHeatIntegral432 β rCut d u mu
      (fun U=>actualPortPhysicalWholeContact432 a (ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin' (O U)))/
      actualPortTargetWholeAdditiveHeatIntegral432 β rCut d u mu (fun _=>1):=by
  intro a r
  obtain ⟨ha,hb,hqa,hqb,hab⟩:=actualPortCenteredAdditiveRoot432 mu hmu
  have hac:a≠0:=by unfold a;exact_mod_cast ha.ne'
  have hq:a*a*(1-r)=1:=by unfold a r;exact_mod_cast hqa
  let b:=a⁻¹
  have hbc:a*b=1:=mul_inv_cancel₀ hac
  have hbb:b*b=1-r:=by
    apply mul_left_cancel₀ (mul_ne_zero hac hac)
    calc
      _=(a*b)*(a*b):=by ring
      _=1:=by rw [hbc,one_mul]
      _=_:=hq.symm
  rw [actualPortTargetNegativePackedMassIntegralAccessor432_eq,actualPortTargetNegativePackedMassIntegralAccessor432_eq]
  let Q:=fun U:Bkg (More N)=>ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin' (O U)
  have hQ:actualPortCenteredPackedSource432 r b Q=(fun U=>actualPortGrassGaussian432
      (r • spin N (Fin 3) actualPortTargetChargeLight432)*O U):=by
    funext U
    unfold actualPortCenteredPackedSource432 Q
    have hE:ExteriorAlgebra.map (b • (1:Op (Tx N (Fin 3)))).toLin'
        (ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin' (O U))=O U:=by
      change ((ExteriorAlgebra.map (b • (1:Op (Tx N (Fin 3)))).toLin').comp
        (ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin')) (O U)=_
      rw [ExteriorAlgebra.map_comp_map,←Matrix.toLin'_mul,smul_mul_smul_comm,one_mul,mul_comm b a,hbc,one_smul,
        Matrix.toLin'_one,ExteriorAlgebra.map_id]
      rfl
    rw [hE]
  have hEmpty:actualPortCenteredPackedSource432 r b (fun _:Bkg (More N)=>1)=
      (fun _=>actualPortGrassGaussian432 (r • spin N (Fin 3) actualPortTargetChargeLight432)*(1:actualPortGrass432 (Tx N (Fin 3)))):=by
    funext U
    unfold actualPortCenteredPackedSource432
    rw [map_one]
  rw [←hQ,←hEmpty,actualPortTargetPackedCenteredRatioDirect432 β rCut d u r a b hq hbb hbc Q]
  exact actualPortTargetCenteredWholeRatio432 β rCut d u mu a hac hq hmu Q
end
end Paper
#print axioms Paper.actualPortAuxWholeContactOne432
#print axioms Paper.actualPortTargetCenteredWholeRatio432
#print axioms Paper.actualPortTargetNegativePackedWholeContactRatio432
