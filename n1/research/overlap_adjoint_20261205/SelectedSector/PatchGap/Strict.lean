import PatchGap.Objective
import HeldChart.North

/-! The normalized trace is bounded by one on the original SU(2). Equality fixes the group element and consequently every rooted flat frame. -/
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

theorem scalar_read (g : SU2) : scalar (fundamental g) = (fundamental g 0 0).re := by
  have h : fundamental g 1 1 = star (fundamental g 0 0) := by
    have a := HeldChart.adjoint g
    rw [Matrix.adjugate_fin_two] at a
    exact congrFun (congrFun a 0) 0
  change traceReal (fundamental g) / 2 = _
  simp [traceReal,Matrix.trace,Fin.sum_univ_two,h]

theorem scalar_le (g : SU2) : scalar (fundamental g) ≤ 1 := by
  rw [scalar_read]
  nlinarith [HeldChart.sphere g,sq_nonneg (fundamental g 0 0).im,
    sq_nonneg (fundamental g 0 1).re,sq_nonneg (fundamental g 0 1).im]

theorem scalar_eq {g : SU2} (e : scalar (fundamental g) = 1) : g = 1 := by
  rw [scalar_read] at e
  have a := HeldChart.sphere g
  rw [e] at a
  have c : (fundamental g 0 0).im = 0 := by
    nlinarith [sq_nonneg (fundamental g 0 1).re,sq_nonneg (fundamental g 0 1).im]
  have d : (fundamental g 0 1).re = 0 := by
    nlinarith [sq_nonneg (fundamental g 0 0).im,sq_nonneg (fundamental g 0 1).im]
  have b : (fundamental g 0 1).im = 0 := by
    nlinarith [sq_nonneg (fundamental g 0 0).im,sq_nonneg (fundamental g 0 1).re]
  apply HeldChart.north (by rw [e]; norm_num) (by simp [fund_one])
  ext i
  fin_cases i <;> simp [HeldChart.vector,c,d,b,fund_one]

omit [Fintype S] in
theorem flat_pair (h : S → SU2) (x y : S) :
    dressed 0 h x y = fundamental (h x*(h y)⁻¹) := by
  simp [dressed,wrap,fund_mul,fund_inv]

theorem flat_minimal {h : S → SU2} {r : S} (e : h r = 1) (m : minimal 0 h) : h = 1 := by
  letI : Nonempty S := ⟨r⟩
  have b := m (fun _ => 1)
  simp only [energy,at_flat,scalar_one,sub_self,Finset.sum_const_zero,zero_div] at b
  have nn (x y : S) : 0 ≤ 1 - scalar (dressed 0 h x y) := by
    rw [flat_pair]
    exact sub_nonneg.mpr (scalar_le _)
  have sn (x : S) : 0 ≤ ∑ y, (1 - scalar (dressed 0 h x y)) :=
    Finset.sum_nonneg fun _ _ => nn _ _
  have q := (div_le_iff₀ (by positivity : 0 < (Fintype.card S : ℝ)^2)).mp b
  rw [zero_mul] at q
  have f := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sn x).mp
    (le_antisymm q (Finset.sum_nonneg fun x _ => sn x))
  funext x
  have a := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => nn x y).mp
    (f x (Finset.mem_univ _)) r (Finset.mem_univ _)
  rw [flat_pair,e,inv_one,mul_one] at a
  exact scalar_eq (sub_eq_zero.mp a).symm

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.scalar_read
#print axioms XuGap.PatchGap.scalar_le
#print axioms XuGap.PatchGap.scalar_eq
#print axioms XuGap.PatchGap.flat_pair
#print axioms XuGap.PatchGap.flat_minimal
