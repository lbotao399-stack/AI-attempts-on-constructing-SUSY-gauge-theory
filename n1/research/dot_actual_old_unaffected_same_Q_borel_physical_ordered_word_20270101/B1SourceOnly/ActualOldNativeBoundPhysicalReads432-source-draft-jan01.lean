import NativeBound.Supply
import ActualOldVisiblePhysicalMarkedReadRegistration432
import ActualOldNativeBoundLiteralBareTemplate432

/-! Actual retained physical Read producer for #2840. Every layer and
origin are the same selected NativeBound.Design.run; use the earlier
actual marked-source receipts rather than a full-array equivariance
assumption or a new map. The true chosen bare terminal must preserve
quarter on its actual typed stencil source. -/
noncomputable section
open Filter Topology
open scoped BigOperators
open ReadingFit LatticeGap LatticeCharacter LevelFlow NativeFlow NativeBound VisibleFlow
namespace ActualOldVisiblePhysical432
variable {tr : Trajectory} (A : Design tr) (x : ℝ) (h : ℕ → ℝ)

structure ActualNativeBoundReadCell432 (d i N : ℕ) (u : A.live d i N) where
  origin : ActualOrigin (A.run d i N u).initial
  after : ∀ S ∈ (A.run d i N u).after, Nonempty (ActualIncoming S)
  template : ∀ n, 0<n → n≤d → ∀ k : NativeBound.Slot n,
    Nonempty (ActualOriginalBareRoster432 tr x h n (E := A.live d)
      fun j M v => (A.run d j M v).terminal n (NativeBound.basis n k))
  terminalSpin : spinTest (A.run d i N u).terminal d

theorem actualNativeBoundReadCell432 (d i N : ℕ) (u : A.live d i N)
    (R : ActualNativeBoundReadCell432 A x h d i N u) :
    startTest (A.run d i N u).initial ∧
    Samples (A.run d i N u).after ∧
    terminalTests (A.run d i N u).terminal d := by
  refine ⟨actualOrigin_startTest _ R.origin, ?_, ?_⟩
  · intro S hS
    obtain ⟨r⟩ := R.after S hS
    exact actualIncoming_layerTest S r
  · have hTemplates := actualOriginalBareTemplates432 A d R.template
    have hGrade := hTemplates.grading u
    exact (test_iff _ _).mpr ((reflection_iff hGrade).mpr R.terminalSpin)

theorem actualNativeBoundReads432
    (R : ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ u : A.live d i N,
      Nonempty (ActualNativeBoundReadCell432 A x h d i N u)) :
    Reads A := by
  intro d
  filter_upwards [R d] with i hi
  filter_upwards [hi] with N hN
  obtain ⟨u,⟨cell⟩⟩ := hN
  exact ⟨u,actualNativeBoundReadCell432 A x h d i N u cell⟩

end ActualOldVisiblePhysical432
