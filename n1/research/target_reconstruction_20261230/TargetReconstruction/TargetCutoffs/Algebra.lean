import TargetReconstruction.TargetCutoffs.Nodes
import Paper.Step03

/-! # Parity in the Grassmann algebra and linearity of the lattice expectation -/

namespace TargetReconstruction
open Paper MeasureTheory ExteriorAlgebra

variable {N : ℕ+}

private lemma parity_ι (v : Component N → ℂ) : gluinoParity (ι ℂ v) = -ι ℂ v := by
  simp only [gluinoParity, map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply, map_neg]

private lemma commute_of_generators (A : Grassmann N) (σ : Grassmann N →ₐ[ℂ] Grassmann N)
    (h : ∀ v, A * ι ℂ v = σ (ι ℂ v) * A) (B : Grassmann N) : A * B = σ B * A := by
  induction B using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r A).symm
  | ι v => exact h v
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]

private lemma generator_mul (v : Component N → ℂ) (B : Grassmann N) :
    ι ℂ v * B = gluinoParity B * ι ℂ v := by
  refine commute_of_generators _ _ (fun w => ?_) B
  rw [parity_ι, neg_mul]
  exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

/-- An even element commutes with every element of the Grassmann algebra. -/
theorem evenCommutes : EvenCommutes := by
  intro N A B hA
  refine commute_of_generators A (AlgHom.id ℂ _) (fun v => ?_) B
  change A * ι ℂ v = ι ℂ v * A
  rw [generator_mul, hA]

/-- Two odd elements of the Grassmann algebra anticommute. -/
theorem oddAnticommutes : OddAnticommutes := by
  intro N A B hA hB
  have h : ∀ v, A * ι ℂ v = gluinoParity (ι ℂ v) * A := by
    intro v
    rw [parity_ι, neg_mul, generator_mul, hA, neg_mul, neg_neg]
  rw [commute_of_generators A gluinoParity h B, hB, neg_mul]

open scoped ComplexOrder in
/-- The normalized expectation is complex linear on tame observables and sends one to one. -/
theorem linearExpectation : LinearExpectation := by
  intro N β c hc
  have hi := (Paper.step03 (N := N)).2.2.2 β c hc
  have hpos := ((Paper.step03 (N := N)).2.2.1 β c hc).2.1
  have hne := (div_ne_zero_iff.mp hpos.ne').1
  let E : Observables N →ₗ[ℂ] ℂ :=
    { toFun := fun O => expectation β c O.1
      map_add' := by
        intro O P
        simp only [expectation, Subalgebra.coe_add, ← add_div]
        apply congrArg (· / latticeIntegral (N:=N) β c (fun _ => 1))
        simp only [latticeIntegral, Pi.add_apply, mul_add, map_add]
        exact integral_add (hi O.1 O.2) (hi P.1 P.2)
      map_smul' := by
        intro z O
        simp only [expectation, latticeIntegral, Subalgebra.coe_smul, Pi.smul_apply, mul_smul_comm,
          map_smul, integral_smul, RingHom.id_apply, smul_div_assoc] }
  exact ⟨E, fun _ => rfl, div_self hne⟩

end TargetReconstruction
