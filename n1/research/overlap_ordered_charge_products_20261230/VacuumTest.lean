import LocalProduct

/-!
# Single localized charge: a necessary and sufficient vacuum test

No mass gap or adjoint convergence assumption enters this step.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {P : Gauge E} {f : Filter I} {L : Set (Family I E)} {X : Family I E}

def Gauge.Vanish (P : Gauge E) (f : Filter I) (x : I → E) : Prop :=
  ∀ k, Tendsto (fun i => P.p k (x i)) f (nhds 0)

theorem Gauge.Moderate.vanish {A} (a : P.Moderate f (fun _ => 1) A) {x : I → E}
    (h : P.Vanish f x) : P.Vanish f (fun i => A i (x i)) := by
  intro k
  obtain ⟨l,m,C,_,hA⟩ := a k
  have lim := (h l).const_mul C
  rw [mul_zero] at lim
  apply squeeze_zero' (.of_forall fun i => P.nonneg k _) _ lim
  filter_upwards [hA] with i hi
  simpa only [one_pow,mul_one] using hi (x i)

theorem vanish_poly (growth : ∀ A ∈ L, P.Moderate f (fun _ => 1) A)
    {x : I → E} (h : P.Vanish f x) {A} (p : Poly L A) :
    P.Vanish f (fun i => A i (x i)) := by
  induction p generalizing x with
  | gen ha => exact (growth _ ha).vanish h
  | unit => exact h
  | plus _ _ ia ib =>
    intro k
    have lim := (ia h k).add (ib h k)
    rw [zero_add] at lim
    exact squeeze_zero (fun i => P.nonneg k _) (fun i => P.add k _ _) lim
  | mul _ _ ia ib => exact ia (ib h)
  | scalar c _ ia =>
    intro k
    have lim := (ia h k).const_mul ‖c‖
    rw [mul_zero] at lim
    exact lim.congr' (.of_forall fun i => (P.scalar k c _).symm)

theorem vacuum_iff (Ω : E) (growth : ∀ A ∈ L, P.Moderate f (fun _ => 1) A)
    (locality : ∀ A ∈ L, Slides f L X A) :
    (∀ A, Poly L A → P.Vanish f (fun i => X i (A i Ω))) ↔
    P.Vanish f (fun i => X i Ω) := by
  refine ⟨fun h => h 1 .unit, fun small A ha k => ?_⟩
  obtain ⟨D, hd, eq⟩ := slides_poly locality ha
  apply (vanish_poly growth small hd k).congr'
  filter_upwards [eq] with i hi
  exact congrArg (P.p k) (DFunLike.congr_fun hi.symm Ω)

#print axioms LocalCharge.Gauge.Vanish
#print axioms LocalCharge.Gauge.Moderate.vanish
#print axioms LocalCharge.vanish_poly
#print axioms LocalCharge.vacuum_iff
end LocalCharge
