import FdSharpClaim
import FdContinuity
import GoT.Lib.Point

/-!
# Polynomial multiplication in the time coordinate and the sharp trace condition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

theorem clock_component (t : ℝ) : clock t 0 = t := by
  simp [clock,EuclideanSpace.single_apply]

theorem clock_norm (t : ℝ) : ‖clock t‖ = ‖t‖ := by
  simp [clock,norm_smul]

theorem clock_cont : Continuous clock := by
  unfold clock
  fun_prop

theorem clock_sum (s t : ℝ) : clock (s+t) = clock s + clock t := add_smul _ _ _

theorem clock_neg (t : ℝ) : clock (-t) = -clock t := neg_smul _ _

def factorTime (a : ℝ) : Test →L[ℂ] Test :=
  1 + (a : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : E4 => (x 0 : ℂ))

theorem factorTime_apply (a : ℝ) (f : Test) (x : E4) :
    factorTime a f x = ((1 + a * x 0 : ℝ) : ℂ) * f x := by
  have q : Function.HasTemperateGrowth (fun y : E4 => (y 0 : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4))).hasTemperateGrowth
  rw [factorTime,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,SchwartzMap.add_apply,SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply q,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

theorem time_weight (a : ℝ) (m : ℕ) (f : Test) (x : E4) :
    (factorTime a ^ m) f x = ((1 + a * x 0 : ℝ) : ℂ) ^ m * f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,factorTime_apply,ih,pow_succ',mul_assoc]

theorem weight_bound (S : Finset (ℕ × ℕ)) (m : ℕ) :
    ∃ (D : ℝ) (P : Finset (ℕ × ℕ)), 0 ≤ D ∧ ∀ f : Test,
      sn S ((factorTime 1 ^ m) f) + sn S ((factorTime (-1) ^ m) f) ≤ D * sn P f := by
  let p := S.sup (schwartzSeminormFamily ℂ E4 ℂ)
  let q : Seminorm ℂ Test :=
    p.comp (factorTime 1 ^ m).toLinearMap + p.comp (factorTime (-1) ^ m).toLinearMap
  have c : Continuous q := ((continuous_sup S).comp (factorTime 1 ^ m).continuous).add
    ((continuous_sup S).comp (factorTime (-1) ^ m).continuous)
  obtain ⟨P,D,_,b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) q c
  exact ⟨D,P,D.2,fun f => b f⟩

theorem weighted_trace {A : MatrixForm T} (q : TraceZero A)
    (V : T.L) (f : Test) (v w : T.U.smooth) (m : ℕ) (a t : ℝ) :
    A V (tr (-clock t) ((factorTime a ^ m) f)) v w =
      ((1 + a*t : ℝ) : ℂ) ^ m * A V (tr (-clock t) f) v w := by
  have e : A V (tr (-clock t) ((factorTime a ^ m) f)) =
      A V ((((1 + a*t : ℝ) : ℂ) ^ m) • tr (-clock t) f) := by
    apply q
    intro x hx
    simp only [tr,SchwartzMap.compSubConstCLM_apply,SchwartzMap.smul_apply,smul_eq_mul,
      time_weight,sub_neg_eq_add,PiLp.add_apply,hx,zero_add,clock_component]
  rw [e,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]

#print axioms FieldReconstruction.clock_component
#print axioms FieldReconstruction.clock_norm
#print axioms FieldReconstruction.clock_cont
#print axioms FieldReconstruction.clock_sum
#print axioms FieldReconstruction.clock_neg
#print axioms FieldReconstruction.factorTime
#print axioms FieldReconstruction.factorTime_apply
#print axioms FieldReconstruction.time_weight
#print axioms FieldReconstruction.weight_bound
#print axioms FieldReconstruction.weighted_trace
end FieldReconstruction
