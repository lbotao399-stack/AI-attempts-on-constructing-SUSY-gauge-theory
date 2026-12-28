import D4Bridge.PivotFraction
import D4Bridge.RootAlgebra

/-! Products of root actions with regular arguments, including the factorization with the first pivot inverted. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {X : Type} {R : Subalgebra ℂ (X → ℂ)} {A : Λ →* Module.End ℂ V}

variable (h : shearPolynomial B A) {a b c : X → ℂ}

include h in
theorem regular_lower (e : regularPair R a) :
    regularAction R A (fun x => lowerLift B (a x)) :=
  regular_mul (regular_mul (regular_constant _) (regular_shear h (pair_neg e).1 (pair_neg e).2))
    (regular_constant _)

include h in
theorem regular_torus (e : regularPair R a) (d : regularPair R a⁻¹) :
    regularAction R A (fun x => rootDiagonal B (a x)) :=
  regular_mul (regular_mul (regular_mul (regular_shear h e.1 e.2)
    (regular_lower h (pair_neg d))) (regular_shear h e.1 e.2)) (regular_constant _)

include h in
theorem regular_pivot (ha : regularPair R a) (hb : regularPair R b) (hc : regularPair R c) :
    regularAction (pivotAlgebra R (absPivot a) (abs_mem ha)) A
      (fun x => pivotProduct B (a x) (b x) (c x)) := by
  have r := pair_inv ha
  have d := pair_mul (pair_inclusion ha hb) r
  simp only [pivotProduct,div_eq_mul_inv]
  exact regular_mul
    (regular_mul (regular_lower h (pair_mul (pair_inclusion ha hc) r))
      (regular_torus h (pair_inclusion ha ha) r))
    (regular_shear h d.1 d.2)

include h in
theorem regular_reading (g : X → Λ) (v : V) (p : Module.Dual ℂ V)
    (ha : regularPair R (fun x => B.matrix (g x) (spinUnit 0) 0))
    (hb : regularPair R (fun x => B.matrix (g x) (spinUnit 1) 0))
    (hc : regularPair R (fun x => B.matrix (g x) (spinUnit 0) 1)) :
    validPivot R (fun x => p (A (g x) v)) (absPivot (fun x => B.matrix (g x) (spinUnit 0) 0)) := by
  have m := abs_mem ha
  let D := pivotAlgebra R _ m
  have e : ∀ w, (fun _ : X => p w) ∈ D := fun w => D.algebraMap_mem (p w)
  refine ⟨m,clear_agree R m (regular_pivot h ha hb hc (fun _ => p) e v) ?_⟩
  intro x hx
  have k := left_ne_zero_of_mul hx
  exact congrArg p (DFunLike.congr_fun (shear_factors h
    (pivot_matrix B (g x) rfl rfl rfl k).symm) v)

#print axioms XuGap.NativeSchwartz.regular_lower
#print axioms XuGap.NativeSchwartz.regular_torus
#print axioms XuGap.NativeSchwartz.regular_pivot
#print axioms XuGap.NativeSchwartz.regular_reading
end XuGap.NativeSchwartz
