import D4Bridge.FiniteSensors
import XuGap.PeriodicShell

/-! Restrict moving probes to a fixed determining set before any moving coefficients are chosen. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Separated I E)

def probeList := sensors ⊤ P.eval

theorem probeList_card : (probeList P).card ≤ Module.finrank ℂ E := by
  exact (finite_sensors ⊤ P.eval).choose_spec.1.trans (Submodule.finrank_le _)

def listedProbes : Separated (probeList P) E where
  eval i := P.eval i
  detects := by
    intro v w h
    apply P.detects
    have a := sensors_detect (W := ⊤) (L := P.eval) (x := v - w) Submodule.mem_top
      (fun i hi => by rw [map_sub,h ⟨i,hi⟩,sub_self])
    exact fun i => sub_eq_zero.mp ((map_sub (P.eval i) v w).symm.trans (a i))

variable {P} {α : Type*} {l : Filter α}

def listedMoving (M : MovingProbes P l) : MovingProbes (listedProbes P) l where
  read t i := M.read t i
  regular i x := M.regular i x

theorem listed_zero {M : MovingProbes P l} {x : α → E}
    (h : ∀ i ∈ probeList P, Tendsto (fun t => M.read t i (x t)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) :=
  (listedMoving M).zero fun i => h i i.property

#print axioms XuGap.NativeSchwartz.probeList
#print axioms XuGap.NativeSchwartz.probeList_card
#print axioms XuGap.NativeSchwartz.listedProbes
#print axioms XuGap.NativeSchwartz.listedMoving
#print axioms XuGap.NativeSchwartz.listed_zero
end XuGap.NativeSchwartz
