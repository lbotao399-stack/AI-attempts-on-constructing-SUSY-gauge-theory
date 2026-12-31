import PatchGap.Frame

/-! Normalized pair energy for an averaged path matrix. The two summation variables remain ordered. No self pair is removed. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

def scalar : Mat2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun M := traceReal M / 2
    map_add' M N := by simp [traceReal,add_div]
    map_smul' u M := by
      simp [traceReal,Complex.real_smul]
      ring }

theorem scalar_one : scalar 1 = 1 := by
  change traceReal 1 / 2 = 1
  norm_num [traceReal]

theorem scalar_cyclic (M N : Mat2) : scalar (M*N) = scalar (N*M) := by
  change traceReal (M*N) / 2 = traceReal (N*M) / 2
  rw [traceReal,traceReal,Matrix.trace_mul_comm]

theorem scalar_frame (g : SU2) (M : Mat2) : scalar (wrap g g M) = scalar M := by
  rw [wrap,scalar_cyclic _ (star _),← mul_assoc,fund_unitaryL,one_mul]

theorem scalar_color (c : Fin 3) (M : Mat2) :
    scalar (colorBasis c*M) = -coord c M := by
  change traceReal (colorBasis c*M)/2 = -(-(1/2) * traceReal (colorBasis c*M))
  ring

def energy (M : Pairs S) (h : S → SU2) : ℝ :=
  (∑ x, ∑ y, (1-scalar (dressed M h x y))) / (Fintype.card S : ℝ)^2

def minimal (M : Pairs S) (h : S → SU2) := ∀ k, energy M h ≤ energy M k

def paired (M : Pairs S) := ∀ x y, M y x = star (M x y)

omit [Fintype S] in
theorem reverse_pair {M : Pairs S} (h : S → SU2) (p : paired M) (x y : S) :
    dressed M h y x = star (dressed M h x y) := by
  rw [dressed,dressed,wrap_star,p,star_add,star_one]

theorem energy_left (M : Pairs S) (h : S → SU2) (g : SU2) :
    energy M (fun x => g * h x) = energy M h := by
  have b (x y : S) : dressed M (fun x => g * h x) x y = wrap g g (dressed M h x y) := by
    simp only [dressed,wrap,fund_mul,star_mul,mul_assoc]
  simp only [energy,b,scalar_frame]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.scalar
#print axioms XuGap.PatchGap.scalar_one
#print axioms XuGap.PatchGap.scalar_cyclic
#print axioms XuGap.PatchGap.scalar_frame
#print axioms XuGap.PatchGap.scalar_color
#print axioms XuGap.PatchGap.energy
#print axioms XuGap.PatchGap.minimal
#print axioms XuGap.PatchGap.paired
#print axioms XuGap.PatchGap.reverse_pair
#print axioms XuGap.PatchGap.energy_left
