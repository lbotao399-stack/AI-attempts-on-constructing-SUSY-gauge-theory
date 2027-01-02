import ActualOldNativeAPHSlackPlaqRebind432
import ActualNativeMatrixSubmatrixEquivOpNorm432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeAPSlackNormRegular432(U:Config N.val)(cut:NativeSite N.val)
    (h:∀x:Site N.val,∀i j:Fin 4,i≠j→‖adMatrix (plaquetteGroup U x i j)-1‖≤1/60):
    ‖actualOldNativeBareCutSlack432 cut U‖≤actualOldNativeBareBlockRho432:=by
  have hY:=YM.CF.Lat.band actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut
    (actualOldNativeAPPlaquetteRegular432 N U h)
  have hB:=hY.good
  rw [←actualOldNativeAPSlackRebind432 N U cut]
  change ‖(YM.CF.slack (YM.CF.Lat.frame actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut).H).submatrix
    (actualOldNativeAPSlotEquiv432 N) (actualOldNativeAPSlotEquiv432 N)‖≤_
  rw [actualNativeMatrixSubmatrixEquivOpNorm432]
  exact hB
theorem actualOldNativeAPColumnSqLe432(A:Op N.val)(q:Slot N.val):
    (∑p:Slot N.val,‖A p q‖^2)≤‖A‖^2:=by
  classical
  let e:EuclideanSpace ℂ (Slot N.val):=WithLp.toLp 2 (Pi.single q 1)
  have he:‖e‖=1:=by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑x:Slot N.val, ‖(Pi.single q (1:ℂ):Slot N.val→ℂ) x‖^2)=1
    rw [Finset.sum_eq_single q]
    · simp
    · intro x _ hx;simp [Pi.single_eq_of_ne hx]
    · simp
  have h:=A.l2_opNorm_mulVec e
  rw [he,mul_one] at h
  have hp:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hp
  simpa [e,Matrix.mulVec_single_one] using hp
theorem actualOldNativeAPSiteHSsqLe432(A:Op N.val)(x y:Site N.val):
    actualOldNativeBareSiteBlockHSsq432 A x y≤12*‖A‖^2:=by
  classical
  unfold actualOldNativeBareSiteBlockHSsq432
  rw [Finset.sum_comm]
  have hrow(b:Fin 4×Fin 3):
      (∑a:Fin 4×Fin 3,‖A (x,a.1,a.2) (y,b.1,b.2)‖^2)≤‖A‖^2:=by
    let emb:(Fin 4×Fin 3)↪Slot N.val:=
      ⟨fun a=>(x,a.1,a.2),fun a b h=>Prod.ext (congrArg (fun p:Slot N.val=>p.2.1) h)
        (congrArg (fun p:Slot N.val=>p.2.2) h)⟩
    calc
      _=∑p∈Finset.univ.map emb,‖A p (y,b.1,b.2)‖^2:=by rw [Finset.sum_map];rfl
      _≤∑p:Slot N.val,‖A p (y,b.1,b.2)‖^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
      _≤_:=actualOldNativeAPColumnSqLe432 N A (y,b.1,b.2)
  exact (Finset.sum_le_sum (fun b _=>hrow b)).trans_eq (by norm_num [Fintype.card_prod])
theorem actualOldNativeAPCappedPowerInactiveRegular432(U:Config N.val)(cut:NativeSite N.val)
    (h:∀x:Site N.val,∀i j:Fin 4,i≠j→‖adMatrix (plaquetteGroup U x i j)-1‖≤1/60)(k:ℕ):
    actualOldNativeBareCutCappedPower432 cut U k=(actualOldNativeBareCutSlack432 cut U)^k:=by
  apply actualOldNativeBareCutCappedPowerEq432
  intro x y
  let T:=actualOldNativeBareCutSlack432 cut U
  have hT:‖T‖≤actualOldNativeBareBlockRho432:=actualOldNativeAPSlackNormRegular432 N U cut h
  have hP:‖T^k‖≤actualOldNativeBareBlockRho432^k:=
    (norm_pow_le T k).trans (pow_le_pow_left₀ (norm_nonneg _) hT k)
  have hP2:=pow_le_pow_left₀ (norm_nonneg (T^k)) hP 2
  apply (actualOldNativeAPSiteHSsqLe432 N (T^k) x y).trans
  unfold actualOldNativeBareBlockScale432
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [←pow_mul,Nat.mul_comm k 2] using hP2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPSlackNormRegular432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPSiteHSsqLe432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPCappedPowerInactiveRegular432
