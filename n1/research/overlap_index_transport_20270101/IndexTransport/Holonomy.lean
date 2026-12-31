import IndexTransport.Angles
import IndexTransport.Transport

/-! Invariance on the original active fields for arbitrary scalar spin holonomies. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

theorem base_angles : phases (0 : Fin 4 → ℝ) = fun _ => 1 := by
  funext i
  simp [phases]

variable {n : ℕ} [NeZero n] {β : ℝ} {U : Config n}

theorem angular (g : gaugeDensity β U ≠ 0) (θ : Fin 4 → ℝ) :
    signIndex (rotate U (circular θ)).H = signIndex (wilsonH U) := by
  have e := transport (fun y => rotate U (circular y))
    (fun y => small U (circular y) β g) (h_cont U) θ 0
  have init : (rotate U (circular 0)).H = wilsonH U := by
    have b (z : Fin 4 → ℂ) (p : Circular z) (a : z = fun _ => 1) :
        (rotate U p).H = wilsonH U := by
      subst z
      exact initial U
    exact b _ _ base_angles
  exact e.trans (congrArg signIndex init)

theorem holonomy (g : gaugeDensity β U ≠ 0) {z : Fin 4 → ℂ} (p : Circular z) :
    signIndex (rotate U p).H = signIndex (wilsonH U) := by
  obtain ⟨θ,rfl⟩ : ∃ θ, phases θ = z := ⟨_,angles z p⟩
  exact angular g θ

theorem on_support (r : ActualU1FiniteRegulator) (V : r.gaugeConfig)
    (g : gaugeDensity r.beta V ≠ 0) {z : Fin 4 → ℂ} (p : Circular z) :
    signIndex (rotate V p).H = (indexValue r V : ℂ) :=
  (holonomy g p).trans (original r V g)

end IndexTransport

#print axioms IndexTransport.base_angles
#print axioms IndexTransport.angular
#print axioms IndexTransport.holonomy
#print axioms IndexTransport.on_support
