import TargetVacuumContinuation.Agreement
import TargetReconstruction.Statements.OneInputs

/-! The real selection tests depend on no values off the physical parameter interval. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
variable {P : Schedules} (H : Continuations P)

theorem at_iff (l i : ℕ) (q : ℕ → ℕ) {δ : ℝ} (h : δ ∈ Icc P.lo P.hi) (d r e : ℝ) :
    ((continued H).family.slice l).At δ i q d r e ↔ (P.family.slice l).At δ i q d r e := by
  have v : (fun j => (((continued H).family.slice l).F i (q j) δ).re) =
      (fun j => ((P.family.slice l).F i (q j) δ).re) :=
    funext fun j => congrArg Complex.re (real_readings H l i (q j) h).1
  exact ⟨fun a => ⟨a.pos,v ▸ a.vacuum,a.ratio,a.energy⟩,
    fun a => ⟨a.pos,v.symm ▸ a.vacuum,a.ratio,a.energy⟩⟩

theorem seen_iff (i : ℕ) (q : ℕ → ℕ) {δ : ℝ} (h : δ ∈ Icc P.lo P.hi) (d r : ℝ) :
    (continued H).model.Seen δ i q d r ↔ P.model.Seen δ i q d r := by
  have v : (fun j => ((continued H).model.F i (q j) δ).re) =
      (fun j => (P.model.F i (q j) δ).re) :=
    funext fun j => congrArg Complex.re (real_readings H 0 i (q j) h).1
  exact ⟨fun a => ⟨a.pos,v ▸ a.vacuum,a.ratio⟩,
    fun a => ⟨a.pos,v.symm ▸ a.vacuum,a.ratio⟩⟩

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.at_iff
#print axioms TargetVacuumContinuation.seen_iff
