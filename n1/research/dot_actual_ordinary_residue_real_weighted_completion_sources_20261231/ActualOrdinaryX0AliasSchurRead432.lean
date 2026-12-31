import ActualOrdinaryPhysicalResidueParseval432

/-! Actual before-L X0 alias Schur and its genuine complex
perturbation. The fixed U0 transform preserves the norm with
one L^4 factor, which cancels from the input and output.
No arbitrary new alias matrix or coarse chart. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualX0ResiduePhysicalEquiv432 (step:ActualOrdinaryHistoryStep):
    Paper.Lattice (actualOrdinaryResiduePeriod432 step)≃HistAlias step.L where
  toFun:=actualA0FineResidue432 step
  invFun r:=fun i=>((r i).val:ZMod (actualOrdinaryResiduePeriod432 step).val)
  left_inv x:=by
    funext i
    have h:(x i).val<step.L:=ZMod.val_lt _
    simp [actualA0FineResidue432,Nat.mod_eq_of_lt h,ZMod.natCast_zmod_val,actualOrdinaryResiduePeriod432]
  right_inv r:=by
    funext i
    apply Fin.ext
    simp [actualA0FineResidue432,actualOrdinaryResiduePeriod432,
      ZMod.val_natCast_of_lt (r i).isLt,Nat.mod_eq_of_lt (r i).isLt]

theorem actualX0PhysicalResidueParseval432 (step:ActualOrdinaryHistoryStep)(a:HistAlias step.L→ℂ):
    (∑x:Paper.Lattice (actualOrdinaryResiduePeriod432 step),
      ‖actualPhysicalResidueSynthesis432 step.L 0 a (actualA0FineResidue432 step x)‖^2)=
      (step.L:ℝ)^4*(∑l:HistAlias step.L,‖a l‖^2):=by
  rw [←actualPhysicalResidueParseval432 step.L step.hL]
  exact Fintype.sum_equiv (actualX0ResiduePhysicalEquiv432 step) _ _ (fun _=>rfl)

def actualX0AliasSchurSquareConst432 (step:ActualOrdinaryHistoryStep):ℝ:=
  16*((ActualStationarySide432 step-1:ℕ):ℝ)*(ActualStationarySide432 step:ℝ)*
    ((2*step.J+6:ℕ):ℝ)^4

theorem actualX0PhysicalResidueInputParseval432 (step:ActualOrdinaryHistoryStep)
    (a:HistAlias step.L→Fin 4→ℂ):
    (∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,
      ‖actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2)
        (actualA0FineResidue432 step e.1)‖^2)=
      (step.L:ℝ)^4*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [actualX0PhysicalResidueParseval432,←Finset.mul_sum]
  rw [Finset.sum_comm]

theorem actualX0AliasRealSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (∑l:HistAlias step.L,‖actualPhysicalX0AliasMode432 step p a 0 l‖^2)≤
      actualX0AliasSchurSquareConst432 step*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=by
  have h:=actualX0ResidueRealSchur432 step p hr hJ
    (fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2) (actualA0FineResidue432 step e.1))
  simp_rw [actualX0ResidueFullAliasMatrixRead432] at h
  rw [actualX0PhysicalResidueParseval432,actualX0PhysicalResidueInputParseval432] at h
  apply (le_of_mul_le_mul_left _ (by positivity:(0:ℝ)<(step.L:ℝ)^4))
  unfold actualX0AliasSchurSquareConst432
  simpa [mul_assoc,mul_comm,mul_left_comm] using h

theorem actualX0ResidueSynthesisSub432 (L:ℕ)(p:HistMomentum)(a b:HistAlias L→ℂ)(r:HistAlias L):
    actualPhysicalResidueSynthesis432 L p (a-b) r=
      actualPhysicalResidueSynthesis432 L p a r-actualPhysicalResidueSynthesis432 L p b r:=by
  simp [actualPhysicalResidueSynthesis432,mul_sub,Finset.sum_sub_distrib]

theorem actualX0AliasComplexDifferenceSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (∑l:HistAlias step.L,‖actualPhysicalX0AliasMode432 step p a 0 l-
      actualPhysicalX0AliasMode432 step (actualX0ResidueRealMomentum432 p) a 0 l‖^2)≤
      (actualX0ResidueDifferenceCap432 step p)^2*actualX0AliasSchurSquareConst432 step*
        (∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=by
  have h:=actualX0ResidueDifferenceSchur432 step p hSmall hJ
    (fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2) (actualA0FineResidue432 step e.1))
  simp_rw [Matrix.sub_mulVec,Pi.sub_apply,actualX0ResidueFullAliasMatrixRead432,
    ←actualX0ResidueSynthesisSub432] at h
  rw [actualX0PhysicalResidueParseval432,actualX0PhysicalResidueInputParseval432] at h
  apply (le_of_mul_le_mul_left _ (by positivity:(0:ℝ)<(step.L:ℝ)^4))
  unfold actualX0AliasSchurSquareConst432
  simpa [Pi.sub_apply,mul_assoc,mul_comm,mul_left_comm] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0AliasComplexDifferenceSchur432
