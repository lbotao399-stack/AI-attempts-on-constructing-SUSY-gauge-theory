import ExactContacts.MovedPatch

/-!
# Measurability of the incidence relation for moving balls
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

def incidence (n : ℕ) (ε : ℝ) :=
  {z : Config n × Config n | z.2 ∈ patch z.1 ε}

theorem open_incidence (n : ℕ) (ε : ℝ) : IsOpen (incidence n ε) := by
  let F := fun (i : Link n) (z : Config n × Config n) =>
    ‖fundamental (z.2 i) - fundamental (z.1 i)‖
  have c (i : Link n) : Continuous (F i) :=
    ((fundamental_continuous.comp ((continuous_apply i).comp continuous_snd)).sub
      (fundamental_continuous.comp ((continuous_apply i).comp continuous_fst))).norm
  have q : incidence n ε = ⋂ i, {z | F i z < ε} := by
    ext z
    rw [incidence,mem_setOf,mem_iInter,patch_mem]
    rfl
  rw [q]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (c i) continuous_const

def movingPairs (V : Config n) (t ε : ℝ) :=
  (fun z : Config n × Config n => (transport V t z.1,z.2)) ⁻¹' incidence n ε

theorem moving_measurable (V : Config n) (t ε : ℝ) : MeasurableSet (movingPairs V t ε) := by
  have H : Measurable (fun z : Config n × Config n => (transport V t z.1,z.2)) :=
    ((transport_measurable V t).comp measurable_fst).prodMk measurable_snd
  exact (open_incidence n ε).measurableSet.preimage H

theorem source_measurable (V W : Config n) (t ε : ℝ) :
    MeasurableSet (sourceBall V W t ε) := by
  have e : sourceBall V W t ε = (fun U => (U,W)) ⁻¹' movingPairs V t ε := rfl
  rw [e]
  exact (moving_measurable V t ε).preimage (measurable_id.prodMk measurable_const)

end ExactContacts.Radial
