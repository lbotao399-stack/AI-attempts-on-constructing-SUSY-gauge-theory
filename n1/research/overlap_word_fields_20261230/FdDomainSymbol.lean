import FdDomainRatio

/-!
# A spatial derivative of the regularized orbit factors through one energy power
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

theorem time_phase (p : E4) :
    phase (EuclideanSpace.single 0 1) p = Complex.I * (p 0 : ℂ) := by
  simp [phase,EuclideanSpace.single_apply]

theorem ratio_symbol (t : ℝ) (x : E4) :
    (fun p => ratio x p * (heat t p + (-Complex.I) * slope t (EuclideanSpace.single 0 1) p)) =
      slope t x := by
  funext p
  by_cases h : p ∈ forwardCone
  · simp only [ratio,slope,Set.indicator_of_mem h,time_phase]
    have k : (1 : ℂ) + p 0 ≠ 0 := by
      have j : (0 : ℝ) < 1 + p 0 := by linarith [h.1]
      rw [← Complex.ofReal_one,← Complex.ofReal_add,ne_eq,Complex.ofReal_eq_zero]
      exact j.ne'
    have q : (-Complex.I) * (Complex.I * (p 0 : ℂ) * heat t p) = (p 0 : ℂ) * heat t p := by
      rw [← mul_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
    rw [q]
    field_simp
    ring
  · simp [ratio,slope,h]

theorem ratio_read (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) (x : E4) :
    B.read (ratio x) (T.U.energy 1 (warm B h v)) = B.read (slope t x) v := by
  have e (a : E4) : (T.U.gen a (warm B h v) : T.H) = B.read (slope t a) v := by
    change fderiv ℝ (fun y => T.U.trans y (B.read (heat t) v)) 0 a = _
    rw [(orbit_deriv B h v 0).fderiv]
    exact Move.trans_zero T.U _
  rw [← ratio_symbol t x,B.mul _ _ (ratio_bdd x)
    (add_bdd (heat_bdd h.le) (mul_bdd (const_bdd _) (slope_bdd h _))),
    B.add _ _ (heat_bdd h.le) (mul_bdd (const_bdd _) (slope_bdd h _)),
    B.smul _ _ (slope_bdd h _),ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  simp only [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,
    PoincareRep.P,if_true,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,e]
  rfl

#print axioms FieldReconstruction.time_phase
#print axioms FieldReconstruction.ratio_symbol
#print axioms FieldReconstruction.ratio_read
end FieldReconstruction
