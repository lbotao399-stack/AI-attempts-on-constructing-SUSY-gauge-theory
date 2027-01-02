import ActualOldNativeSignedPhysicalBoxCore432
import ActualOldNativeSignedFiniteMass432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualAffectedCoarseBoxPrice851
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSignedBoxNMass : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSignedBoxMMass : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedFineBoxRow432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(k:ℝ)(hk:0≤k)(h:H)(z:C×Fin 3):
    ∑p:F,|fineBoxCoef (actualOldNativeSignedFineBox432 L R h) k p z|≤
      k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4):=by
  let e:=actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h
  let zz:C×Fin 3:=(actualOldNativeAffineRegisteredFaceEquiv432 h z.1,z.2)
  have hh:=actualOldNativeFiniteMassEquiv432 e
    (fun p:F=>fineBoxCoef (actualOldNativeSignedFineBox432 L R h) k p z)
    (fun p:F=>actualOldNativeFineBoxCoef432 L R k p zz)
    (fun p=>actualOldNativeSignedFineBoxCoef432 L R k h p z)
  exact (le_of_eq hh).trans (actualOldNativeFineBoxCoefRow432 L R hL hNM k hk zz)

theorem actualOldNativeSignedFineBoxCol432(L R:ℕ)(k:ℝ)(hk:0≤k)(h:H)(p:F):
    ∑z:C×Fin 3,|fineBoxCoef (actualOldNativeSignedFineBox432 L R h) k p z|≤18*k*(2*(R:ℝ)+1)^4:=by
  let e:=(actualOldNativeAffineRegisteredFaceEquiv432 (n:=M.val) h).prodCongr (Equiv.refl (Fin 3))
  let pp:F:=actualOldNativeAffineRegisteredFaceEquiv432 h p
  have hh:=actualOldNativeFiniteMassEquiv432 e
    (fun z:C×Fin 3=>fineBoxCoef (actualOldNativeSignedFineBox432 L R h) k p z)
    (fun z:C×Fin 3=>actualOldNativeFineBoxCoef432 L R k pp z)
    (fun z=>actualOldNativeSignedFineBoxCoef432 L R k h p z)
  exact (le_of_eq hh).trans (actualOldNativeFineBoxCoefColumn432 L R k hk pp)

theorem actualOldNativeSignedNoiseBoxRow432(hm:1<M.val)(h:H)(z:C×Fin 3):
    ∑b:B,|noiseBoxCoef (actualOldNativeSignedNoiseBox432 h) b z|≤4:=by
  let e:=actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h
  let zz:C×Fin 3:=(actualOldNativeAffineRegisteredFaceEquiv432 h z.1,z.2)
  have hh:=actualOldNativeFiniteMassEquiv432 e
    (fun b:B=>noiseBoxCoef (actualOldNativeSignedNoiseBox432 h) b z)
    (fun b:B=>actualOldNativeNoiseBoxCoef432 b zz)
    (fun b=>actualOldNativeSignedNoiseBoxCoef432 h b z)
  exact (le_of_eq hh).trans (actualOldNativeNoiseBoxCoefRow432 hm zz)

theorem actualOldNativeSignedNoiseBoxCol432(h:H)(b:B):
    ∑z:C×Fin 3,|noiseBoxCoef (actualOldNativeSignedNoiseBox432 h) b z|≤1458:=by
  let e:=(actualOldNativeAffineRegisteredFaceEquiv432 (n:=M.val) h).prodCongr (Equiv.refl (Fin 3))
  let bb:B:=actualOldNativeAffineSignedStoredEquiv432 h b
  have hh:=actualOldNativeFiniteMassEquiv432 e
    (fun z:C×Fin 3=>noiseBoxCoef (actualOldNativeSignedNoiseBox432 h) b z)
    (fun z:C×Fin 3=>actualOldNativeNoiseBoxCoef432 bb z)
    (fun z=>actualOldNativeSignedNoiseBoxCoef432 h b z)
  exact (le_of_eq hh).trans (actualOldNativeNoiseBoxCoefColumn432 bb)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineBoxRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineBoxCol432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseBoxRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseBoxCol432
