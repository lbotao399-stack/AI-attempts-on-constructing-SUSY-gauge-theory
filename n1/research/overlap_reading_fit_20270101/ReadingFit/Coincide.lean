import ReadingFit.Columns

/-! The measured and smooth versions can use different Taylor tables. Equality of the unprojected sample spaces suffices for equality of the two fits on the same arrays and columns. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {D : Family V X}
variable (U : Tests X V)

def Tests.samplesIn :=
  ∀ a : U.probes, ∃ c : T.probes, T.orders c = U.orders a ∧ T.sample c = U.sample a

theorem Tests.switch (e : T.samplesIn U) {x : Responses X}
    (h : readings T.read b d x = 0) : readings U.read b d x = 0 := by
  apply (U.bare_iff _).mpr
  intro a α l v
  obtain ⟨c,k,t⟩ := e a
  rw [← t]
  exact (T.bare_iff x).mp h c α l (k.symm ▸ v)

theorem Tests.same_fit (e : T.samplesIn U)
    (h : OnMenu T.read D b d) (k : OnMenu U.read D b d) :
    fit T.read D b d = fit U.read D b d := by
  apply LinearMap.ext
  intro x
  apply k.unique.mp
  have r := T.switch U e (h.zero x)
  change readings U.read b d (x - spanMap D b d (fit T.read D b d x)) = 0 at r
  rw [map_sub,sub_eq_zero] at r
  exact r.symm

theorem Tests.same_remove (e : T.samplesIn U)
    (h : OnMenu T.read D b d) (k : OnMenu U.read D b d) :
    remove T.read D b d = remove U.read D b d := by
  rw [remove,remove,T.same_fit U e h k]

end ReadingFit

#print axioms ReadingFit.Tests.switch
#print axioms ReadingFit.Tests.same_fit
#print axioms ReadingFit.Tests.same_remove
