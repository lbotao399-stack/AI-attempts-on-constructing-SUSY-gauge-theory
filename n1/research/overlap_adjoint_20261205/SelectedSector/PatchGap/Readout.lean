import PatchGap.RotatedInputs

/-! On the minimizing branch read the derivative of the group-valued predictor itself, in the original gauge and with the inverse on the right. -/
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

def slope (Q : Config n → SU2) (V : Config n) (z : Coordinate n) :=
  deriv (fun t => fundamental (Q (vary V z t))) 0

def rightRead (Q : Config n → SU2) (V : Config n) (c : Fin 3) (z : Coordinate n) :=
  coord c (slope Q V z * star (fundamental (Q V)))

def Predictor.branch (V : Config n) (Q : Config n → SU2) :=
  ∀ z : Coordinate n, ∀ᶠ t in 𝓝 (0:ℝ), p.chosen (vary V z t) (Q (vary V z t))

def Predictor.chart (V : Config n) (g : Site n → SU2) :=
  ∀ᶠ x in 𝓝 (p.input (gauge g V)), p.b.good x

theorem Predictor.read_germ {Q : Config n → SU2} (h : p.branch V Q)
    (c : p.chart V g) :
    (fun t => normalize (p.b.mean (p.input (gauge g (vary V z t))))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => wrap (g p.start) (g p.finish) (fundamental (Q (vary V z t)))) := by
  have d := (p.turned_line V z g).continuousAt
  rw [ContinuousAt,vary_zero] at d
  filter_upwards [d.eventually c,h z] with t ok e
  exact (((p.realized _ ok).2 _).mp (p.chosen_gauge _ g e)).symm

theorem undo_wrap (a b : SU2) (M : Mat2) : wrap a⁻¹ b⁻¹ (wrap a b M) = M := by
  simp only [wrap,fund_inv,star_star,← mul_assoc,fund_unitaryL,one_mul]
  rw [mul_assoc,fund_unitaryL,mul_one]

theorem wrap_deriv (a b : SU2) {f : ℝ → Mat2} {X : Mat2} (h : HasDerivAt f X 0) :
    HasDerivAt (fun t => wrap a b (f t)) (wrap a b X) 0 :=
  (h.const_mul _).mul_const _

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.slope
#print axioms XuGap.PatchGap.rightRead
#print axioms XuGap.PatchGap.Predictor.branch
#print axioms XuGap.PatchGap.Predictor.chart
#print axioms XuGap.PatchGap.Predictor.read_germ
#print axioms XuGap.PatchGap.undo_wrap
#print axioms XuGap.PatchGap.wrap_deriv
