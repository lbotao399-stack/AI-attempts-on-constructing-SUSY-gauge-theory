import FrameRotations.Average

/-! Clearing denominators on one diagonal torus. Any infinite set of complex units is determining, with no degree uniformity in the cutoff. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

def Cleared (f : ℂˣ → ℂ) : Prop :=
  ∃ (n : ℕ) (p : Polynomial ℂ), ∀ z : ℂˣ, (z : ℂ) ^ n * f z = p.eval (z : ℂ)

theorem Cleared.const (a : ℂ) : Cleared (fun _ => a) :=
  ⟨0,.C a,fun _ => by simp⟩

theorem Cleared.direct : Cleared (fun z => z) := ⟨0,.X,fun _ => by simp⟩

theorem Cleared.inverse : Cleared (fun z => ↑(z⁻¹)) := ⟨1,1,fun _ => by simp⟩

variable {f h : ℂˣ → ℂ}

theorem Cleared.add (a : Cleared f) (b : Cleared h) : Cleared (fun z => f z + h z) := by
  obtain ⟨n,p,u⟩ := a
  obtain ⟨m,q,v⟩ := b
  refine ⟨n+m,Polynomial.X ^ m * p + Polynomial.X ^ n * q,fun z => ?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    ← u z,← v z,pow_add]
  ring

theorem Cleared.mul (a : Cleared f) (b : Cleared h) : Cleared (fun z => f z * h z) := by
  obtain ⟨n,p,u⟩ := a
  obtain ⟨m,q,v⟩ := b
  refine ⟨n+m,p*q,fun z => ?_⟩
  rw [Polynomial.eval_mul,← u z,← v z,pow_add]
  ring

theorem Cleared.vanish (a : Cleared f) (u : ℕ → ℂˣ) (h : Injective u)
    (b : ∀ n, f (u n) = 0) (z : ℂˣ) : f z = 0 := by
  obtain ⟨n,p,e⟩ := a
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (show Injective (fun i => (u i : ℂ)) from fun _ _ e => h (Units.ext e))).mono ?_
    rintro _ ⟨i,rfl⟩
    change p.eval (u i : ℂ) = Polynomial.eval (u i : ℂ) 0
    rw [← e,b,mul_zero,Polynomial.eval_zero]
  simp only [hp,Polynomial.eval_zero] at e
  exact (mul_eq_zero.mp (e z)).resolve_left (pow_ne_zero _ (Units.ne_zero z))

end FrameRotations

#print axioms FrameRotations.Cleared.const
#print axioms FrameRotations.Cleared.direct
#print axioms FrameRotations.Cleared.inverse
#print axioms FrameRotations.Cleared.add
#print axioms FrameRotations.Cleared.mul
#print axioms FrameRotations.Cleared.vanish
