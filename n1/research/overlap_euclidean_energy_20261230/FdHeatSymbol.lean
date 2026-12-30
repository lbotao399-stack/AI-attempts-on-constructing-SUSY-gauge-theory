import FdHeatPhase

/-!
# The derivative as a continuous real linear map in the displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

open GoT.CalculusLaws

theorem slope_add (t : ℝ) (x y : E4) :
    slope t (x+y) = fun p => slope t x p + slope t y p := by
  funext p
  by_cases h : p ∈ forwardCone
  · simp only [slope,Set.indicator_of_mem h,phase,PiLp.add_apply,add_mul,Finset.sum_add_distrib]
    push_cast
    ring
  · simp [slope,h]

theorem slope_scale (t a : ℝ) (x : E4) :
    slope t (a • x) = fun p => (a : ℂ) * slope t x p := by
  funext p
  by_cases h : p ∈ forwardCone
  · simp only [slope,Set.indicator_of_mem h,phase,PiLp.smul_apply,smul_eq_mul,
      mul_assoc,← Finset.mul_sum]
    push_cast
    ring
  · simp [slope,h]

theorem half_heat (t : ℝ) (p : E4) :
    heat t p = heat (t/2) p * heat (t/2) p := by
  simp only [heat,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem split_slope (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (x : E4) (v : T.H) :
    B.read (slope t x) v = B.read (heat (t/2)) (B.read (slope (t/2) x) v) := by
  rw [← ContinuousLinearMap.mul_apply,
    ← B.mul _ _ (heat_bdd (half_pos h).le) (slope_bdd (half_pos h) x)]
  have q : slope t x = fun p => heat (t/2) p * slope (t/2) x p := by
    funext p
    by_cases k : p ∈ forwardCone
    · rw [slope,slope,Set.indicator_of_mem k,Set.indicator_of_mem k,half_heat t p]
      ring
    · simp [slope,k]
  rw [q]

def derivative (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) : E4 →L[ℝ] T.H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => B.read (slope t x) v
      map_add' := by
        intro x y
        rw [slope_add,B.add _ _ (slope_bdd h x) (slope_bdd h y),ContinuousLinearMap.add_apply]
      map_smul' := by
        intro a x
        rw [slope_scale,B.smul _ _ (slope_bdd h x),ContinuousLinearMap.smul_apply,
          Complex.coe_smul,RingHom.id_apply] }

#print axioms FieldReconstruction.slope_add
#print axioms FieldReconstruction.slope_scale
#print axioms FieldReconstruction.half_heat
#print axioms FieldReconstruction.split_slope
#print axioms FieldReconstruction.derivative
end FieldReconstruction
