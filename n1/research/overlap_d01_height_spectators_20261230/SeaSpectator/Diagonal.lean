import SeaSpectator.Joint

/-! The price at a moving atom is Borel. Restricting a pulled-back packet to the diagonal avoids a choice of enumeration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {X : Type*} [MeasurableSpace X]
variable {S : X → Finset ℝ} {a : X → ℝ → ℂ}

def coefficient (S : X → Finset ℝ) (a : X → ℝ → ℂ) (p : X × ℝ) :=
  if p.2 ∈ S p.1 then a p.1 p.2 else 0

theorem diagonal (h : chart S a) : Measurable (coefficient S a) := by
  let w : (X × ℝ) × ℝ → ℂ := fun t => if t.2 = t.1.2 then 1 else 0
  have hm : Measurable w :=
    Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
      measurable_const measurable_const
  have h' := joint (pull_chart (Y:=X × ℝ) h measurable_fst) hm
  unfold reads packet at h'
  convert h' using 1
  funext p
  simp [w,ite_mul,Finset.sum_ite_eq',coefficient]

theorem measurable_phase : Measurable phase := by
  unfold phase
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  exact (Complex.continuous_ofReal.comp continuous_norm).measurable.div measurable_id

def witness (S : X → Finset ℝ) (a : X → ℝ → ℂ) (p : X × ℝ) := phase (coefficient S a p)

theorem witness_meas (h : chart S a) : Measurable (witness S a) :=
  measurable_phase.comp (diagonal h)

omit [MeasurableSpace X] in
theorem witness_norm (S : X → Finset ℝ) (a : X → ℝ → ℂ) (p : X × ℝ) :
    ‖witness S a p‖ = 1 := phase_norm _

omit [MeasurableSpace X] in
theorem attains (S : X → Finset ℝ) (a : X → ℝ → ℂ) (x : X) :
    packet S a (witness S a) x = ((∑ c ∈ S x, ‖a x c‖ : ℝ) : ℂ) := by
  unfold packet
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  simpa [witness,coefficient,hc] using phase_read (a x c)

#print axioms XuGap.SeaSpectator.coefficient
#print axioms XuGap.SeaSpectator.diagonal
#print axioms XuGap.SeaSpectator.measurable_phase
#print axioms XuGap.SeaSpectator.witness
#print axioms XuGap.SeaSpectator.witness_meas
#print axioms XuGap.SeaSpectator.witness_norm
#print axioms XuGap.SeaSpectator.attains

end XuGap.SeaSpectator
