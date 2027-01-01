import Step05ActualNativeCoarseFourier432
import Step05ActualNativeBlochCell432

/-! DFT of a genuine unit-cell displacement: coarse quotient
phase is kept for arbitrary signed offsets, not reduced by hand. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {M:ℕ}[NeZero M]

def rawTopBlochMeshPhase432(k:RawTopCoarseFourierSite432 M):Fin 4→Circle:=
  fun i=>ZMod.toCircle (k i)

theorem rawTopBlochCellPhaseFromMesh432(L:ℕ)(x:RawTopBlochCoord432)(k:RawTopCoarseFourierSite432 M):
    rawTopBlochCellPhase432 L (fun i=>(rawTopBlochMeshPhase432 k i:ℂ)) x=
      (rawTopCoarsePhase432 k (fun i=>((x i/(L:ℤ)):ZMod M)):ℂ):=by
  unfold rawTopBlochCellPhase432 rawTopCoarsePhase432 rawTopBlochMeshPhase432
  have h (s:Finset (Fin 4)):
      (∏i∈s,(ZMod.toCircle (k i):ℂ)^(x i/(L:ℤ)))=
        (ZMod.toCircle (∑i∈s,k i*((x i/(L:ℤ)):ZMod M)):ℂ):=by
    classical
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s hi ih=>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,AddChar.map_add_eq_mul,Circle.coe_mul]
      congr 1
      have he:(x i/(L:ℤ)) • k i=k i*((x i/(L:ℤ)):ZMod M):=by rw [zsmul_eq_mul,mul_comm]
      rw [←he,AddChar.map_zsmul_eq_zpow,Circle.coe_zpow]
  exact h Finset.univ

def rawTopBlochShiftedCell432(L:ℕ)(hL:0<L)
    (f:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432)
    (y:RawTopCoarseFourierSite432 M):ℂ:=
  f (y+fun i=>((x i/(L:ℤ)):ZMod M)) (rawTopBlochCellResidue432 L hL x)

theorem rawTopBlochShiftedCellDFT432(L:ℕ)(hL:0<L)
    (f:RawTopCoarseFourierSite432 M→RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432)
    (k:RawTopCoarseFourierSite432 M):
    rawTopCoarseDFT432 (rawTopBlochShiftedCell432 L hL f x) k=
      rawTopBlochExtend432 L hL (fun i=>(rawTopBlochMeshPhase432 k i:ℂ))
        (fun r=>rawTopCoarseDFT432 (fun y=>f y r) k) x:=by
  unfold rawTopBlochShiftedCell432 rawTopBlochExtend432
  rw [rawTopBlochCellPhaseFromMesh432]
  exact rawTopCoarseDFTShift432 (fun y=>f y (rawTopBlochCellResidue432 L hL x)) (fun i=>((x i/(L:ℤ)):ZMod M)) k

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochShiftedCellDFT432
