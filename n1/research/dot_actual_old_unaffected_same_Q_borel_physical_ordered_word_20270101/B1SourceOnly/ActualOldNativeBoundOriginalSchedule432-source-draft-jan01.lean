import ActualOldNativeBoundPhysicalReads432
import ActualOldNativeBoundLocalFromOriginalColumns432

/-! Exact final Schedule constructor from the original fixed receipts.
This consumes NativeBound itself, not the superseded inverse/product
workaround. The level list is the actual after list in each active
history and common bounded source prices cover all active periods. -/
noncomputable section
open Filter Topology
open scoped BigOperators NativeBound
open ReadingFit LatticeGap LatticeCharacter LevelFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432
variable {tr : Trajectory} (A : Design tr) (x : ℝ) (h : ℕ → ℝ) (J : ℕ → ℕ)

/-- Literal fixed indexed physical local receipt. The already computed
source theorem supplies Local from original Eq4+5, not an arbitrary
different incoming column. -/
theorem actualOriginalLevelTests432 {d s : ℕ} (R : List (Layer Field d))
    (C : ℕ → ℝ)
    (h : ∀ i : Fin R.length, Local (R.get i) (C (s+i.val))) :
    levelTests C s R := by
  induction R generalizing s with
  | nil => trivial
  | cons S R ih =>
      refine ⟨?_,?_⟩
      · simpa using h ⟨0,by simp⟩
      · apply ih
        intro i
        simpa [Nat.add_assoc,Nat.add_comm 1 i.val] using h i.succ

theorem actualOriginalNativeBoundSchedule432
    (decrease : Antitone tr.a) (large : 1<x)
    (sizes : A.w=window decrease large)
    (fermion : ∀ s,1≤h s) (late : Tendsto J atTop atTop)
    (template : ∀ d n, 0<n → n≤d → ∀ k : NativeBound.Slot n,
      Nonempty (ActualOriginalBareRoster432 tr x h n (E := A.live d)
        fun i N u => (A.run d i N u).terminal n (NativeBound.basis n k)))
    (hLocalSource : ∀ d, ∃ C : ℕ→ℝ,
      (∀ᶠ s in atTop, 2*C s≤ratioAt tr s ^ delay J s) ∧
      ∀ i N (u : A.live d i N) (j : Fin (A.run d i N u).after.length),
        Local ((A.run d i N u).after.get j) (C (A.q d+j.val)))
    (raw : ∀ d (k : NativeBound.Slot d), ∃ M : ℝ,0≤M ∧
      ∀ i N (u : A.live d i N),
        ‖rawRead (A.run d i N u).initial (roster d k)‖≤M)
    (block : ∀ d (a b : Menu true d) (k : NativeBound.Slot (level b)), ∃ M : ℝ,0≤M ∧
      ∀ i N (u : A.live d i N),
        ‖readBlock (A.run d i N u).initial a b (NativeBound.basis _ k)‖≤M) :
    Schedule A x h J where
  decrease := decrease
  large := large
  sizes := sizes
  fermion := fermion
  late := late
  template := fun d=>actualOriginalBareTemplates432 A d (template d)
  localEstimate := by
    intro d
    obtain ⟨C,hLate,hLocal⟩:=hLocalSource d
    exact ⟨C,hLate,fun i N u=>actualOriginalLevelTests432 (A.run d i N u).after C (hLocal i N u)⟩
  raw := raw
  block := block

end ActualOldVisiblePhysical432
