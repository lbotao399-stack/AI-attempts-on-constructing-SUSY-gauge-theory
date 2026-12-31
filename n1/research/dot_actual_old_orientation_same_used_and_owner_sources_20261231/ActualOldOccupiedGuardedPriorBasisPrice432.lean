import ActualOldOccupiedInheritedVariantPointPrice432
import ActualOldOccupiedPhysicalPrincipalMargin432
import ActualOldLaterPhysicalRoleBasisEnvelope432

/-! Actual prior role pointwise common basis price on the NEW
guarded physical source. E/K keep previous exact raw coefficient
prices; current optional structural unit has only empty mark
and empty exterior basis mass. No duplicate current scalar cost
in the prior bank. True physical charts/profile receipts named.
Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{E K Optional Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [Fintype Mark][LinearOrder Mark][LinearOrder (SignedSlot (Slot N.val))]
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
variable (T:Prior)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))

/-- Actual E raw branch ignores int; only genuine remote
variant needs int and strict principal margin. -/
theorem actualOldOccupiedGuardedEReadPrice432(c:Copy)(I:Finset Mark)(B:Basis)
    (p:ℝ)(hP:‖actualOutputCoefficient B (T.oldE c I)‖≤p)
    (hh:0≤R.hardE c∧R.hardE c≤1)
    (hi:0≤R.intE c∧R.intE c≤1):
    ‖actualOutputCoefficient B ((actualOldOccupiedGuardedPrior432 T R).oldE c I)‖≤p:=by
  unfold actualOldOccupiedGuardedPrior432
  cases hv:R.variant c
  · have he:actualOldOccupiedESelected432 .raw (R.good c) (R.hardE c) (R.intE c) (T.oldE c I)=
      actualOldOccupiedESelected432 .raw (R.good c) (R.hardE c) 0 (T.oldE c I):=rfl
    rw [he]
    exact actualOldOccupiedEPointBasisCap432 .raw (R.good c) (R.hardE c) 0 (T.oldE c I) B p
      hP hh.1 hh.2 (by simp) (by simp) (by simp)
  · have hr:R.remote c=true:=by simpa [actualOldOccupiedEVariantValid432,hv] using R.valid c
    exact actualOldOccupiedEPointBasisCap432 .principal _ _ _ _ B p hP hh.1 hh.2 hi.1 hi.2
      (R.principalMargin c hr)
  · have hr:R.remote c=true:=by simpa [actualOldOccupiedEVariantValid432,hv] using R.valid c
    exact actualOldOccupiedEPointBasisCap432 .companion _ _ _ _ B p hP hh.1 hh.2 hi.1 hi.2
      (R.principalMargin c hr)

theorem actualOldOccupiedGuardedKReadPrice432(k:K)(I:Finset Mark)(B:Basis)
    (p:ℝ)(hP:‖actualOutputCoefficient B (T.oldK k I)‖≤p)(hh:0≤R.hardK k∧R.hardK k≤1):
    ‖actualOutputCoefficient B ((actualOldOccupiedGuardedPrior432 T R).oldK k I)‖≤p:=by
  unfold actualOldOccupiedGuardedPrior432
  split
  · rw [map_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans hP
  · simpa using (norm_nonneg (actualOutputCoefficient B (T.oldK k I))).trans hP

theorem actualOldOccupiedUnitExteriorCoeff432(B:Basis):
    actualOutputCoefficient B (1:OldInheritedExt432 N.val)=if B=∅ then 1 else 0:=by
  classical
  have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
  rw [←he]
  simp [actualOutputCoefficient,Module.Basis.coord_apply]

section ActualLaterRole
variable {G:Type}[Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)(m:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog m
local notation "Prior0"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(K:=K)(S:=Optional)(Mark:=Mark)(mult:=fun e=>m (.inl e))

def actualOldGuardedRoleCommonPrice432
    (pE:(Σe:E,Fin (m (.inl e)))→Finset Mark→Basis→ℝ)
    (pK:K→Finset Mark→Basis→ℝ):Role→Finset Mark→Basis→ℝ
  | .inl e=>pE e
  | .inr (.inl _)=>fun I B=>if I=∅ ∧ B=∅ then 1 else 0
  | .inr (.inr k)=>pK k

/-- Literal common role price for the guarded bank consumed by
actualOldLaterPhysicalRoleChoice and the full chosen positive
pre-sum. Does not derive previous emitted source price. -/
theorem actualOldGuardedRoleCommonPriceBound432
    (T:Prior0)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=fun e=>m (.inl e)))
    (pE:(Σe:E,Fin(m (.inl e)))→Finset Mark→Basis→ℝ)
    (pK:K→Finset Mark→Basis→ℝ)
    (hE:∀e I B,‖actualOutputCoefficient B (T.oldE e I)‖≤pE e I B)
    (hK:∀k I B,‖actualOutputCoefficient B (T.oldK k I)‖≤pK k I B)
    (hHard:∀e,0≤R.hardE e∧R.hardE e≤1)(hInt:∀e,0≤R.intE e∧R.intE e≤1)
    (hHardK:∀k,0≤R.hardK k∧R.hardK k≤1)
    (role:Role)(I:Finset Mark)(B:Basis):
    ‖actualOutputCoefficient B (actualOldLaterPhysicalRoleEntry432 D SLog m
      (actualOldOccupiedGuardedPrior432 T R) role I)‖≤
      actualOldGuardedRoleCommonPrice432 D SLog m pE pK role I B:=by
  rcases role with e|u|k
  · exact actualOldOccupiedGuardedEReadPrice432 T R e I B _ (hE e I B) (hHard e) (hInt e)
  · by_cases hi:I=∅ <;> by_cases hb:B=∅ <;>
      simp [actualOldLaterPhysicalRoleEntry432,actualOldOccupiedGuardedPrior432,
        actualOldGuardedRoleCommonPrice432,actualOldOccupiedUnitExteriorCoeff432,hi,hb]
  · exact actualOldOccupiedGuardedKReadPrice432 T R k I B _ (hK k I B) (hHardK k)

end ActualLaterRole
end
end Step17Source.Occupied.Marked