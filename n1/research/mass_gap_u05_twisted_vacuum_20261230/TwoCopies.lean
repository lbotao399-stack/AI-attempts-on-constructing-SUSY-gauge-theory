import TwistedVacuum.Cone
import TwistedVacuum.Bounds

/-! An integral bound from positivity on two copies of the same half-space. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {Z : Type} {F G : Z → Z → ℝ}


def doubled (F G : Z → Z → ℝ) (x y : Bool × Z) :=
  if x.1 = y.1 then F x.2 y.2 else G x.2 y.2

def interchange (x : Bool × Z) : Bool × Z := (!x.1, x.2)

theorem copies (h : Tested (doubled F G)) : Reflection (doubled F G) interchange where
  symm := h.swap
  positive := h.pos
  isometry := by
    rintro ⟨s,x⟩ ⟨t,y⟩
    cases s <;> cases t <;> rfl
  adjoint := by
    rintro ⟨s,x⟩ ⟨t,y⟩
    cases s <;> cases t <;> rfl

theorem doubled_bound {P Q : X → X → ℝ} (h : Tested (doubled P Q))
    (hp : Continuous (Function.uncurry P)) (hq : Continuous (Function.uncurry Q)) :
    |total μ Q| ≤ total μ P := by
  let b := fun x : X => (false,x)
  let f := fun _ : X => (1 : ℝ)
  have c : cut (doubled P Q) b f = P := by funext x y; simp [cut,b,f,doubled]
  have e : exit (doubled P Q) interchange b f = Q := by
    funext x y
    simp [exit,b,f,doubled,interchange]
  have hc : Continuous (Function.uncurry (cut (doubled P Q) b f)) := by rw [c]; exact hp
  have he : Continuous (Function.uncurry (exit (doubled P Q) interchange b f)) := by rw [e]; exact hq
  simpa only [c,e] using (copies h).bound (μ := μ) b f hc he

#print axioms TwistedVacuum.doubled
#print axioms TwistedVacuum.interchange
#print axioms TwistedVacuum.copies
#print axioms TwistedVacuum.doubled_bound

end TwistedVacuum
end
