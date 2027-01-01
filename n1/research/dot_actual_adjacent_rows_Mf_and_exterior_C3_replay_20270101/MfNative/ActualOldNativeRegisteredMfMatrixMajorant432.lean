import ActualOldNativeRegisteredMfOriginalWeightedMass432

/-! Direct signed original registered M_f value and its
positive majorant. All finite lift labels and actual copied
Ubar coefficient remain literal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R:ℕ)
local notation "Fibre"=>HistDoubledTwo×Fin 3

theorem actualOldNativeRegisteredMfFullRead432(Ubar':Config N.val)(x:Site N.val)(y:Site M.val)
    (a b:Fibre)(h:∀u:Fin 4→Fin (2*R+1),
      registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) (boundedLiftVector R u) y→
      ∀e∈actualA0OriginalNativeRawRegisteredRouteReads432 step x (boundedLiftVector R u),Ubar e=Ubar' e):
    registeredOrdinaryMf S step row Ubar R x y a.1 b.1 a.2 b.2=
      registeredOrdinaryMf S step row Ubar' R x y a.1 b.1 a.2 b.2:=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  split
  · rename_i hu
    rw [actualOldNativeRegisteredMfRoute432]
    exact actualOldNativeRegisteredMfScalarRead432 step S row Ubar Ubar' R x
      (boundedLiftVector R u) a.1 b.1 a.2 b.2 (h u hu)
  · rfl

def actualOldNativeRegisteredMfMatrixMajorant432(η:ℝ)(x:Site N.val)(y:Site M.val)(a b:Fibre):ℝ:=
  ∑u:Fin 4→Fin (2*R+1),
    if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) (boundedLiftVector R u) y then
      actualOldNativeRegisteredMfPathWeightedAbs432 step S row Ubar R η x (boundedLiftVector R u) a b else 0

theorem actualOldNativeRegisteredMfMatrixMajorantBound432(η:ℝ)(hη:0≤η)
    (x:Site N.val)(y:Site M.val)(a b:Fibre):
    |registeredOrdinaryMf S step row Ubar R x y a.1 b.1 a.2 b.2|≤
      actualOldNativeRegisteredMfMatrixMajorant432 step S row Ubar R η x y a b:=by
  classical
  unfold registeredOrdinaryMf actualOldNativeRegisteredMfMatrixMajorant432
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u _
  split
  · rename_i hu
    rw [if_pos hu,actualOldNativeRegisteredMfRoute432]
    unfold actualOldNativeRegisteredMfPathWeightedAbs432
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  · rename_i hu
    rw [if_neg hu,abs_zero]

theorem actualOldNativeRegisteredMfMatrixMajorantRow432(η:ℝ)(x:Site N.val)(a:Fibre):
    (∑v:Site M.val×Fibre,actualOldNativeRegisteredMfMatrixMajorant432 step S row Ubar R η x v.1 a v.2)=
      ∑u:Fin 4→Fin (2*R+1),actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x (boundedLiftVector R u) a:=by
  classical
  unfold actualOldNativeRegisteredMfMatrixMajorant432 actualOldNativeRegisteredMfRowLiftMass432
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_filter]

theorem actualOldNativeRegisteredMfMatrixMajorantCol432(η:ℝ)(y:Site M.val)(b:Fibre):
    (∑v:Site N.val×Fibre,actualOldNativeRegisteredMfMatrixMajorant432 step S row Ubar R η v.1 y v.2 b)=
      ∑u:Fin 4→Fin (2*R+1),actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y (boundedLiftVector R u) b:=by
  classical
  unfold actualOldNativeRegisteredMfMatrixMajorant432 actualOldNativeRegisteredMfColLiftMass432
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_filter]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfFullRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfMatrixMajorantBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfMatrixMajorantRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfMatrixMajorantCol432
