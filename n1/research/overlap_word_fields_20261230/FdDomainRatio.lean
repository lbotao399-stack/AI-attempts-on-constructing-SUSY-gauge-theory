import FdDomainClaim
import FdHeatEnd

/-!
# A uniformly bounded spectral ratio in every translation direction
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

def ratio (x : E4) : E4 → ℂ :=
  forwardCone.indicator fun p => phase x p / (1 + (p 0 : ℂ))

theorem ratio_le (x p : E4) : ‖ratio x p‖ ≤ 4 * ‖x‖ := by
  by_cases h : p ∈ forwardCone
  · have h0 := h.1
    rw [ratio,Set.indicator_of_mem h,norm_div,← Complex.ofReal_one,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    exact (phase_le x h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · rw [ratio,Set.indicator_of_not_mem h,norm_zero]
    positivity

theorem ratio_bdd (x : E4) : BddSymbol (ratio x) := by
  refine ⟨?_,4 * ‖x‖,ratio_le x⟩
  unfold ratio phase
  apply Measurable.indicator _ cone_meas
  fun_prop

theorem ratio_add (x y : E4) :
    ratio (x+y) = fun p => ratio x p + ratio y p := by
  funext p
  by_cases h : p ∈ forwardCone
  · simp only [ratio,Set.indicator_of_mem h,phase,PiLp.add_apply,add_mul,Finset.sum_add_distrib]
    push_cast
    ring
  · simp [ratio,h]

theorem ratio_scale (a : ℝ) (x : E4) :
    ratio (a • x) = fun p => (a : ℂ) * ratio x p := by
  funext p
  by_cases h : p ∈ forwardCone
  · simp only [ratio,Set.indicator_of_mem h,phase,PiLp.smul_apply,smul_eq_mul,
      mul_assoc,← Finset.mul_sum]
    push_cast
    ring
  · simp [ratio,h]

def spatialJet (B : T.U.BorelCalculus) (v : T.H) : E4 →L[ℝ] T.H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => B.read (ratio x) v
      map_add' := by
        intro x y
        rw [ratio_add,B.add _ _ (ratio_bdd x) (ratio_bdd y),ContinuousLinearMap.add_apply]
      map_smul' := by
        intro a x
        rw [ratio_scale,B.smul _ _ (ratio_bdd x),ContinuousLinearMap.smul_apply,
          Complex.coe_smul,RingHom.id_apply] }

theorem jet_le (B : T.U.BorelCalculus) (x : E4) (v : T.H) :
    ‖B.read (ratio x) v‖ ≤ 4 * ‖v‖ * ‖x‖ := by
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (B.bound _ (ratio_bdd x) _ (ratio_le x)) (norm_nonneg v))).trans
      (le_of_eq (by ring))

#print axioms FieldReconstruction.ratio
#print axioms FieldReconstruction.ratio_le
#print axioms FieldReconstruction.ratio_bdd
#print axioms FieldReconstruction.ratio_add
#print axioms FieldReconstruction.ratio_scale
#print axioms FieldReconstruction.spatialJet
#print axioms FieldReconstruction.jet_le
end FieldReconstruction
