import ActualOldSignedPhysicalBoundarySet432
import ActualOldSignedBoxOwnerMasks432

/-! Literal scalar physical Box (10.5) transported to every signed
Moving chart. One raw tagged Q is evaluated on identity field.
Sign/permutation changes scalar chord only by conjugation/inverse;
physical fine Box radius grows by4 and noise boundary set is exact.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X0 Xh:I)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
variable (hFine0:∀p,X0.fx p=p.1∧X0.fμ p=orderedFaceAxis p.2 0∧X0.fν p=orderedFaceAxis p.2 1)
variable (hFineh:∀p,Xh.fx p=p.1∧Xh.fμ p=orderedFaceAxis p.2 0∧Xh.fν p=orderedFaceAxis p.2 1)
variable (hCoarse0:∀q,X0.cx q=q.1∧X0.cμ q=orderedFaceAxis q.2 0∧X0.cν q=orderedFaceAxis q.2 1)
variable (hCoarseh:∀q,Xh.cx q=q.1∧Xh.cμ q=orderedFaceAxis q.2 0∧Xh.cν q=orderedFaceAxis q.2 1)
variable (hBond0:∀b,X0.bond b=b)(hBondh:∀b,Xh.bond b=b)
variable (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)
variable (hV:Xh.V=actualOldOrdinarySignedNativeField432 M cutC X0.V h)
variable (hQ:Xh.Q=actualOldOrdinarySignedNativeField432 M cutC X0.Q h)

theorem actualOldSignedFineBoxChordCompare432(L R:ℕ)(hL:0<L)(hL2:2≤L)
    (hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)(k:ℝ)(hk:0≤k)(z:C×Fin 3):
    fineBoxValue X0 (actualOldRegisteredFineBox432 L R) k (actualOldSignedNativeFace432 cutC h z.1,z.2)≤
      fineBoxValue Xh (actualOldRegisteredFineBox432 L (R+4)) k z:=by
  classical
  let E:=actualOldSignedNativeFaceEquiv432 cutF h
  let A:=actualOldRegisteredFineBox432 L R (actualOldSignedNativeFace432 cutC h z.1)
  have hsub:A.image E.symm⊆actualOldRegisteredFineBox432 L (R+4) z.1:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    apply actualOldSignedPhysicalBoxPreimage432 cutF cutC h L R hL hL2 hNM hodd z.1
    simpa [E] using hq
  unfold fineBoxValue
  calc
    _=∑p∈A.image E.symm,k*chord (Xh.fineGroup p):=by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro q _
        rw [actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU]
        simp [E]
      · exact fun _ _ _ _ he=>E.symm.injective he
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _=>mul_nonneg hk (Real.sqrt_nonneg _))

theorem actualOldSignedNoiseBoxChordEq432(z:C×Fin 3):
    noiseBoxValue X0 actualOldCoarseBoundarySet432 (actualOldSignedNativeFace432 cutC h z.1,z.2)=
      noiseBoxValue Xh actualOldCoarseBoundarySet432 z:=by
  classical
  unfold noiseBoxValue
  rw [←actualOldSignedPhysicalBoundarySet432 cutC h z.1,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro b _
    exact (actualOldRegisteredSignedNoiseChord432 X0 Xh cutC h hBond0 hBondh hV hQ b).symm
  · exact fun _ _ _ _ he=>(actualOldSignedNativeStoredEquiv432 cutC h).injective he

theorem actualOldSignedPhysicalBoxChord432(L R:ℕ)(hL:0<L)(hL2:2≤L)
    (hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)(k:ℝ)(hk:0≤k)(z:C×Fin 3)
    (hBox:chord (X0.coarseGroup (actualOldSignedNativeFace432 cutC h z.1))≤
      fineBoxValue X0 (actualOldRegisteredFineBox432 L R) k (actualOldSignedNativeFace432 cutC h z.1,z.2)+
      noiseBoxValue X0 actualOldCoarseBoundarySet432 (actualOldSignedNativeFace432 cutC h z.1,z.2)):
    chord (Xh.coarseGroup z.1)≤fineBoxValue Xh (actualOldRegisteredFineBox432 L (R+4)) k z+
      noiseBoxValue Xh actualOldCoarseBoundarySet432 z:=by
  rw [actualOldRegisteredInputSignedChord432 X0 Xh cutC h hCoarse0 hCoarseh hV]
  exact hBox.trans (add_le_add
    (actualOldSignedFineBoxChordCompare432 X0 Xh cutF cutC h hFine0 hFineh hU L R hL hL2 hNM hodd k hk z)
    (actualOldSignedNoiseBoxChordEq432 X0 Xh cutC h hBond0 hBondh hV hQ z).le)
end
end Step17Source.Occupied.Marked
