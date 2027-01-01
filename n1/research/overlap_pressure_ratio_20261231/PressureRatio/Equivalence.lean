import PressureRatio.Small
import PressureRatio.Mass

/-! Exact positive-area criterion for the comparison field, independent of the sign proof. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem sublevel_of_comparison (lat : Lattices F j l) (hd : 0 < d)
    (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {u : ℕ → ℝ} (h : Comparison S d C u) : Sublevel S d C := by
  obtain ⟨wt,η,p,q⟩ := h
  let J := window F C
  haveI : IsFiniteMeasure (volume.restrict J) := by unfold J window; infer_instance
  let δ := (η/2) / (volume.real J + 1)
  have k : 0 < δ := by unfold δ; positivity
  have b : volume.real J * δ ≤ η/2 := by
    have z : δ * (volume.real J + 1) = η/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨η/2,half_pos p,fun ε he => ?_⟩
  filter_upwards [q,uniform_off lat hd wt he k] with i a s
  filter_upwards [a] with N jN
  let E := {x | x ∈ J ∧ ZP F x (i*d) N ≤ Real.exp (ε * vol S d i) * ZA F x (i*d) N}
  have m : MeasurableSet E := (sublevel_closed size hc width _ _ _).measurableSet
  have sub : E ⊆ J := fun _ hx => hx.1
  refine ⟨E,m,sub,?_,fun _ hx => hx.2⟩
  have r := mass_on (I := J) measurableSet_Icc m sub
    (part_int size hc width (wt.pos i) (i*d) N) k
    (fun x _ => (part_bounds F (wt.pos i) _ _ x).2.le)
    (fun x hx miss => s N x (lt_of_not_ge fun le => miss ⟨hx,le⟩))
  linarith [jN.trans r]

theorem sublevel_iff (lat : Lattices F j l) (hd : 0 < d) (size : PartitionSize S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) :
    Sublevel S d C ↔ ∃ u, Comparison S d C u :=
  ⟨of_sublevel lat size hc width, fun ⟨_,h⟩ => sublevel_of_comparison lat hd size hc width h⟩

end PressureRatio

#print axioms PressureRatio.sublevel_of_comparison
#print axioms PressureRatio.sublevel_iff
