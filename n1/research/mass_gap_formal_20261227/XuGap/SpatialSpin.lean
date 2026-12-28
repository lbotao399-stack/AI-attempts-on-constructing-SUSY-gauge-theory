import XuGap.BandDirections
import XuGap.RealOrbit

/-!
# Every spatial axis has a normalized spin lift

Use stereographic coordinates off the south pole and the second column
at that pole. There is no global choice of a continuous spin frame here.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

theorem spinRay_north :
    spinRay (spinUnit 0) = euclidAxis 0 + euclidAxis 3 := by
  ext i
  fin_cases i <;> simp [spinRay,spinUnit,Pi.single_apply,euclidAxis_read]

theorem spatialSpin (x : Spatial) (h : ‖x‖ = 1) :
    ∃ u, spinRay u = euclidAxis 0 + spaceVector x := by
  have e : (x 0)^2 + (x 1)^2 + (x 2)^2 = 1 := by
    have l := congrArg (fun t : ℝ => t^2) h
    simpa only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,one_pow] using l
  have s1 : spaceVector x 1 = x 0 := rfl
  have s2 : spaceVector x 2 = x 1 := rfl
  have s3 : spaceVector x 3 = x 2 := rfl
  have s0 : spaceVector x 0 = 0 := rfl
  by_cases hs : 1 + x 2 = 0
  · have a : x 2 = -1 := by linarith
    have b : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have c : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    refine ⟨spinUnit 1,?_⟩
    ext i
    fin_cases i <;> simp [spinRay,spinUnit,Pi.single_apply,euclidAxis_read,s0,s1,s2,s3,a,b,c]
  let z : ℂ := ⟨x 0/(1+x 2),-x 1/(1+x 2)⟩
  have hn : Complex.normSq z = (1-x 2)/(1+x 2) := by
    simp only [z,Complex.normSq_apply]
    field_simp
    nlinarith
  have ht : nullChart z 0 = 2/(1+x 2) := by
    change 1 + Complex.normSq z = _
    rw [hn]
    field_simp
    ring
  obtain ⟨u,hu⟩ := unitNull_spin z
  refine ⟨u,?_⟩
  rw [hu,unitNull,ht]
  ext i
  fin_cases i <;> simp [nullChart,hn,euclidAxis_read,s0,s1,s2,s3] <;>
    try simp only [z]
  all_goals (field_simp; ring)

#print axioms XuGap.spinRay_north
#print axioms XuGap.spatialSpin

end XuGap
