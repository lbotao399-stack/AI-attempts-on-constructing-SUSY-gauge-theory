import FluxGraphs
import ChargeHamiltonian

/-!
# The closure of each real combination measured directly on local polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (R : FluxReadings g e v) (h : wordGraph s v)

def realReading (z w : ℂ) : W →ₗ[ℂ] H :=
  (z • R.Q 0 + w • R.Q 1) + (conj z • R.bar 0 + conj w • R.bar 1)

theorem real_reading (z w : ℂ) (u : W) :
    (((wordCharges R h).realOp z w).act (v u):H) = realReading R z w u := by
  have a (i) : ((wordCharges R h).physical.Q i (v u):H) = R.Q i u := measured_action R h i u
  have b (i) : ((wordCharges R h).physical.bar i (v u):H) = R.bar i u :=
    measured_reflection R h i u
  change (D3.realCharge (wordCharges R h).physical z w (v u):H) = _
  simp only [realReading,D3.realCharge,LinearMap.add_apply,LinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_smul,a,b]

theorem real_reading_graph (z w : ℂ) :
    readingGraph v (realReading R z w) =
      (((wordCharges R h).realOp z w).unbounded.closure.graph : Set (H × H)) := by
  apply reading_graph h _ (real_reading R h z w)
  intro x p c d
  have a (i) : Tendsto (fun n => R.Q i (p n)) atTop
      (𝓝 ((wordCharges R h).physical.Q i x:H)) :=
    flux_limit h (flux_norm R i).1 (R.pair i) c d
  have b (i) : Tendsto (fun n => R.bar i (p n)) atTop
      (𝓝 ((wordCharges R h).physical.bar i x:H)) := by
    have eq : (wordCharges R h).physical.bar i =
        fluxAction h (flux_norm R i).2 (flux_norm R i).1 (flux_reverse (R.pair i))
          (time_reverse (flux_clock R i)) :=
      (measuredQ R h i).pair.unique (flux_pair_action h _ _ (R.pair i) (flux_clock R i))
    rw [eq]
    exact flux_limit h (flux_norm R i).2 (flux_reverse (R.pair i)) c d
  exact (((a 0).const_smul z).add ((a 1).const_smul w)).add
    (((b 0).const_smul (conj z)).add ((b 1).const_smul (conj w)))

include h in
theorem reading_kernel (x : H) :
    (x,0) ∈ readingGraph v (realReading R 1 0) ∧
      (x,0) ∈ readingGraph v (realReading R 0 1) ↔
    x ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
  rw [real_reading_graph R h,real_reading_graph R h]
  exact charge_kernel (wordCharges R h) x

#print axioms XuGap.EnergyUnits.real_reading
#print axioms XuGap.EnergyUnits.real_reading_graph
#print axioms XuGap.EnergyUnits.reading_kernel

end EnergyUnits
end XuGap
