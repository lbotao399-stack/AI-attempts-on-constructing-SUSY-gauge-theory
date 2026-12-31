import PatchGap.Readout

/-! Differentiability on the original branch and its exact input and output rotation identity. The gauge is independent of the variation parameter. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2)

theorem Predictor.derivative {Q : Config n → SU2} (h : p.branch V Q)
    (ok : p.chart V g) :
    HasDerivAt (fun t => fundamental (Q (vary V z t))) (slope Q V z) 0 ∧
    ∀ c, (∑ i, rot (g p.start) c i * rightRead Q V i z) =
      ∑ j, rot (g z.1.1) j z.2 * p.read (gauge g V) c (z.1,j) := by
  have eq := p.read_germ V z g h ok
  have a : 0 < squared (p.b.mean (p.input (gauge g (vary V z 0)))) := by
    rw [vary_zero]
    exact ok.self_of_nhds.1
  obtain ⟨Y,d,m⟩ := p.b.physical_deriv (p.turned_line V z g) a
  have k := d.congr_of_eventuallyEq eq.symm
  have l := wrap_deriv (g p.start)⁻¹ (g p.finish)⁻¹ k
  simp only [undo_wrap] at l
  have y : slope Q V z = wrap (g p.start)⁻¹ (g p.finish)⁻¹ Y := l.deriv
  refine ⟨by rw [y]; exact l,?_⟩
  intro c
  have e := eq.self_of_nhds
  dsimp only at e
  have w := m c
  rw [e,vary_zero,turned_read] at w
  have u : wrap (g p.start) (g p.finish) (slope Q V z) = Y := by
    rw [y]
    simpa only [inv_inv] using undo_wrap (g p.start)⁻¹ (g p.finish)⁻¹ Y
  rw [← u,wrap_star,wrap_mul,wrap_read] at w
  exact w

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.derivative
