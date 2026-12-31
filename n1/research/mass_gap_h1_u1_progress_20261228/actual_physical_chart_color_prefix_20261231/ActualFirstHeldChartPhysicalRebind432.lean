import ActualFirstSelectedHeldWickSource432
import ActualSmoothCompatiblePhysicalPair432
import ActualProtectedHeldRelativeLog432

/-! Exact client of original registered first selected physical chart.
No extra W or fitted covariance. This source is not a native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualU1GaugeAdmissionU01
open Matrix
open scoped BigOperators Matrix
variable {N M : ℕ+} {I R FineCell CoarseCell : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
namespace ActualFirstHeldPhysicalCoordinates
variable (A : ActualFirstHeldPhysicalCoordinates N I R)

/-- On the literal used selected chart, recover the actual held raw
coordinate at its base predictor. Active originally unfrozen links
may be held during differentiation; originally frozen seed links are
a different bank. All omitted active-coordinate values are exactly
A.unused, never resampled for this local comparison. -/
theorem rawNative_protectedLog_at (z : A.used→ℝ) (i : A.used)
    (hfree : A.frozen (A.w.loc i.val).1 = false)
    (hcap : Real.sqrt (∑c, (actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
      (actualHeldCompletion A.used z A.unused) ((A.w.loc i.val).1,c))^2)
      < Real.pi/2) :
    actualProtectedRelativeLog3
      (A.rawNative z (A.w.loc i.val).1 * (A.Ubar (A.w.loc i.val).1)⁻¹)
      (A.w.loc i.val).2 =
      A.w.mean A.rows i.val + (Real.sqrt A.y)⁻¹*z i := by
  have h := actualHeldNativeField_log_at A.w A.rows (Real.sqrt A.y)⁻¹
    A.Ubar A.UF A.frozen (actualHeldCompletion A.used z A.unused) i.val hfree hcap
  simpa only [rawNative,actualHeldCompletion,dif_pos i.property] using h

/-- Both *different* actual first MID repair arguments in Integrand §1
are smoothly rebound at every actual used z. Reference clip acts on
hard projection of the fine reference repair; raw-tree clip acts on
the actual raw hard projection. The raw fine gauge law is untouched. -/
theorem repaired_smoothMatrix_pair
    (L : ℕ) (cutF : Paper.Lattice N) (U : Config M.val)
    (gf : Site (N*2).val→SU2) (gc : Site M.val→SU2)
    (CF : CellComplex (n:=(N*2).val) (Cell:=FineCell))
    (CC : CellComplex (n:=M.val) (Cell:=CoarseCell))
    (fitF : (A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC : CoarseCell→Site M.val→SU2)
    (aF aC d0 : ℝ) (hd : 0<d0) (hsmall : 2*d0<1)
    (χ : ℝ→ℝ) (hχ : ∀s,4≤s→χ s=0) (forest : ActualAuxiliaryForestPaths N.val)
    (z : A.used→ℝ) (l : Link N.val) :
    let p := A.repaired L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
    actualSmoothRepairedFineLink L p.Ustar p.Vstar (actualAuxiliaryUndoFrame p.Vstar forest)
        d0 χ l = fundamental (p.Vf l) ∧
    actualSmoothRepairedFineLink L p.Ustar (A.rawMID cutF z)
        (actualAuxiliaryUndoFrame (A.rawMID cutF z) forest) d0 χ l =
      fundamental (p.Vcolumn l) := by
  intro p
  constructor
  · change _ = fundamental (repairedFine L p.Ustar p.Vstar
      (actualAuxiliaryUndoFrame p.Vstar forest) d0 χ l)
    exact actualSmoothRepairedFineLink_eq _ _ _ _ _ hd hsmall χ hχ l
  · change _ = fundamental (repairedFine L p.Ustar (A.rawMID cutF z)
      (actualAuxiliaryUndoFrame (A.rawMID cutF z) forest) d0 χ l)
    exact actualSmoothRepairedFineLink_eq _ _ _ _ _ hd hsmall χ hχ l

end ActualFirstHeldPhysicalCoordinates
end Step17Source.Occupied.Marked
