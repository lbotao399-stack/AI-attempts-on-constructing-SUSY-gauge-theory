import D4Bridge.BufferCriterion

/-! Each of the four parity rows admits the same buffered identification. No energy projection occurs between the insertions. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {a w : V} {x y : Spatial}

def parityPair (C : MultipletChart Z F) (x y : Spatial) (a w : V) (p q : Bool) :=
  labelPair Z x y (C.label p a) (C.label q w)

def parityEntry (C : MultipletChart Z F) (x y : Spatial) (a w : V) (p q : Bool) :=
  fun u v => coreObservation C x y p q a w (J.buffered u) (J.buffered v)

theorem label_buffer (C : MultipletChart Z F) (h : x ≠ y) (a w : V) (p q : Bool) :
    bufferReading J (parityPair C x y a w p q) (parityEntry C x y a w p q) := by
  have hx : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  let r := ‖y-x‖/16
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hm : 6*(r+b.rOut) < ‖y-x‖ := by change 6*(r+r) < _; unfold r; linarith
  let P := Z.pointApprox (C.label p a) physicalUnit hr
  let Q := Z.pointApprox (C.label q w) physicalUnit hr
  apply buffer_of_heat
  · intro _ _ hc hd
    exact coherent_of_limit
      (fun j => ((P.A j).placed physicalUnit x).product ((Q.A j).placed physicalUnit y))
      (P.pair_limit Q hm) hc hd
  unfold parityEntry coreObservation
  simp only [dif_pos hx]
  exact heat_pair (x := x) (y := y) P Q hr (by unfold r; linarith)

#print axioms XuGap.NativeSchwartz.parityPair
#print axioms XuGap.NativeSchwartz.parityEntry
#print axioms XuGap.NativeSchwartz.label_buffer
end XuGap.NativeSchwartz
