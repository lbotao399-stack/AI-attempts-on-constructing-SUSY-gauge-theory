import StressReadings.Wall

/-! Compact vacuum words realizing the charge defect. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
open scoped GoT.LineDeriv SchwartzMap

/-- The derivative carries the original time or space translation convention. -/
def shifted (ν : Fin 4) (h : Test) : Test := -(pc ν) • ∂_{EuclideanSpace.single ν (1 : ℝ)} h

theorem shifted_continuous (ν : Fin 4) : Continuous (shifted ν) := by
  have c : Continuous fun h : Test => ∂_{EuclideanSpace.single ν (1 : ℝ)} h :=
    (SchwartzMap.pderivCLM ℂ (EuclideanSpace.single ν (1 : ℝ))).continuous
  exact c.const_smul _

/-- Commutator with momentum subtracted, with no momentum in the formula. -/
def measured (T : Theory) (ν : Fin 4) (V : T.L) (p : Test × Test) : Module.End ℂ T.U.smooth :=
  T.field (T.momentumDensity ν) p.1 * T.field V p.2 -
    T.field V p.2 * T.field (T.momentumDensity ν) p.1 - T.field V (shifted ν p.2)

theorem measured_ad (hf : Fields T) (ν : Fin 4) (V : T.L) (p : Test × Test) :
    measured T ν V p = ad T (T.field V p.2) (T.field (T.momentumDensity ν) p.1 - T.U.P ν) := by
  rw [map_sub, ad_apply, ad_apply, momentum_field hf]
  rfl

theorem measured_adj (hf : Fields T) (ν : Fin 4) (V : T.L) (p : Test × Test) :
    HasAdj (measured T ν V p) := by
  have a := adj_field hf (T.momentumDensity ν) p.1
  have b := adj_field hf V p.2
  exact ((a.mul b).sub (b.mul a)).sub (adj_field hf _ _)

/-- Three explicitly ordered strings of compactly supported fields. -/
def packet (T : Theory) (ν : Fin 4) (V : T.L) (p : Test × Test) (X : Combo T) : Combo T :=
  op (T.momentumDensity ν) p.1 (op V p.2 X) -
    op V p.2 (op (T.momentumDensity ν) p.1 X) - op V (shifted ν p.2) X

theorem packet_compact (ν : Fin 4) (V : T.L) {p : Test × Test} (hp : p ∈ charged)
    {X : Combo T} (hx : X ∈ cpt T) : packet T ν V p X ∈ cpt T := by
  obtain ⟨_, _, _, hh, _, hc⟩ := hp
  have hg := diamond_cpt hh
  exact sub_mem (sub_mem (op_mem hc.1 (op_mem hg hx)) (op_mem hg (op_mem hc.1 hx)))
    (op_mem (deriv_cpt hg _ _) hx)

theorem packet_eval (F : Sector T) (ν : Fin 4) (V : T.L) (p : Test × Test) (X : Combo T) :
    vec F (packet T ν V p X) = measured F.theory ν V p (vec F X) := by
  simp only [packet, map_sub, vec_op]
  rfl

theorem packet_wall (F : Sector T) (hf : Fields F.theory) (n : ℕ) (ν : Fin 4) (V : T.L)
    (h : Test) (X : Combo T) :
    vec F (packet T ν V (wall n, h) X) = defect F.theory n ν V h (vec F X) := by
  rw [packet_eval, measured_ad hf]
  rfl

#print axioms StressReadings.shifted
#print axioms StressReadings.shifted_continuous
#print axioms StressReadings.measured
#print axioms StressReadings.measured_ad
#print axioms StressReadings.measured_adj
#print axioms StressReadings.packet
#print axioms StressReadings.packet_compact
#print axioms StressReadings.packet_eval
#print axioms StressReadings.packet_wall

end StressReadings
