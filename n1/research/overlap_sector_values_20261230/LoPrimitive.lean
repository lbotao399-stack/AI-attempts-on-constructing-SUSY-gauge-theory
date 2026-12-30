import LoFirstClaim

/-!
# Scalar derivatives on a dense set determine a strong derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzFirst
variable {T : Theory}

theorem differentiate {f g : ℝ → T.H} {S : Set T.H}
    (c : Continuous g) (d : Dense S)
    (h : ∀ v ∈ S, ∀ t, HasDerivAt (fun s => ⟪v,f s⟫_ℂ) ⟪v,g t⟫_ℂ t) :
    HasDerivAt f (g 0) 0 := by
  let P := fun s => ∫ t in (0:ℝ)..s, g t
  have eq (s : ℝ) : P s = f s - f 0 := by
    have e : (fun v => ⟪v,P s⟫_ℂ) = fun v => ⟪v,f s - f 0⟫_ℂ := by
      apply Continuous.ext_on d (by fun_prop) (by fun_prop)
      intro v p
      have b : Continuous (fun t => ⟪v,g t⟫_ℂ) := by fun_prop
      have r : ∫ t in (0:ℝ)..s, ⟪v,g t⟫_ℂ = ⟪v,P s⟫_ℂ :=
        (innerSL ℂ v).intervalIntegral_comp_comm (c.intervalIntegrable _ _)
      change ⟪v,P s⟫_ℂ = ⟪v,f s - f 0⟫_ℂ
      rw [← r,inner_sub_right]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => h v p t) (b.intervalIntegrable _ _)
    exact ext_inner_left ℂ (congrFun e)
  have j : HasDerivAt P (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply (j.add_const (f 0)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => by simp [eq])

#print axioms LorentzFirst.differentiate
end LorentzFirst
