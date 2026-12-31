import TargetReconstruction.Statements.AverageInputs

/-! Reflection, conjugation and translation of the literal test functions in Paper.Target. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev time : Space := EuclideanSpace.single 3 1

theorem reverse_time (x : Space) : flip x 3 = -x 3 := by
  simp [flip]
  ring

theorem involution (x : Space) : flip (flip x) = x := by
  unfold flip
  rw [show (x - (2 * x 3) • time) 3 = -x 3 from reverse_time x, mul_neg, neg_smul]
  abel

def mirror : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flip
      invFun := flip
      left_inv := involution
      right_inv := involution
      map_add' := by
        intro x y
        simp only [flip, PiLp.add_apply, mul_add, add_smul]
        abel
      map_smul' := by
        intro r x
        simp only [flip, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
          smul_sub, smul_smul, mul_left_comm (2:ℝ) r] }

def reflected (f : Test) : Test :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mirror f)

def moved (t : ℝ) (f : Test) : Test := SchwartzMap.compSubConstCLM ℂ (t • time) f

theorem reflected_apply (f : Test) (x : Space) : reflected f x = conj (f (flip x)) := rfl

theorem moved_apply (t : ℝ) (f : Test) (x : Space) : moved t f x = f (x - t • time) := rfl

theorem reflected_support (f : Test) :
    tsupport (reflected f) = flip ⁻¹' tsupport f := by
  have e : Function.support (reflected f) = Function.support (f ∘ mirror.toHomeomorph) := by
    ext x
    simp only [Function.mem_support, reflected_apply, Function.comp_apply, ne_eq, map_eq_zero]
    rfl
  change closure (Function.support (reflected f)) = _
  rw [e]
  exact tsupport_comp_eq_preimage f mirror.toHomeomorph

theorem compact_reflected {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (reflected f) := by
  change IsCompact (tsupport (reflected f))
  rw [reflected_support]
  exact mirror.toHomeomorph.isCompact_preimage.mpr h

theorem compact_moved (t : ℝ) {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (moved t f) := h.comp_homeomorph (Homeomorph.subRight (t • time))

theorem moved_support (t : ℝ) (f : Test) (x : Space) :
    x ∈ tsupport (moved t f) ↔ x - t • time ∈ tsupport f := by
  change x ∈ tsupport (f ∘ (Homeomorph.subRight (t • time))) ↔ _
  rw [tsupport_comp_eq_preimage]
  rfl

end
end TargetReconstruction.ShortTest
