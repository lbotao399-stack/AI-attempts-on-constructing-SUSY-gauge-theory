import XuGap.WeakPair

/-!
# Extracting the scalar, polarized mean and angular current

All three words are obtained by evaluating the same bilinear
maps on fixed vectors. The multiplication order is retained.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {s a v w : V}
variable (O : WilsonTable E V)
variable {O A}

def WilsonTable.weak.scalar (e : O.weak A P₀ L s s) : TestExpansion P₀ (ρ.meanTest L s) where
  n := O.n
  c := O.c
  op _ j := O.op j (1,0) s s
  rem _ k := by
    have h := e.tested k 1 (Or.inl rfl)
    rw [A.constant] at h
    exact h

def WilsonTable.weak.insertion (e : O.weak A P₀ L s a) (f : O.weak A P₀ L a s) :
    TestExpansion P₀ (ρ.sumTest L s a) where
  n := O.n
  c := O.c
  op _ := O.both s a (1,0)
  rem _ k := by
    have h := e.sum f k 1 (Or.inl rfl)
    rw [A.constant] at h
    exact h

def WilsonTable.weak.wave (e : O.weak A P₀ L s a) (f : O.weak A P₀ L a s) :
    TestExpansion P₀ (A.current L s a) where
  n := O.n
  c := O.c
  op b := O.both s a (0,b)
  rem b k := by
    have h := e.sum f k (A.val b) (Or.inr ⟨b,rfl⟩)
    rw [A.direction] at h
    exact h

omit [Fintype α] in
theorem WilsonTable.weak.restriction (e : O.weak A P₀ L s a) (f : O.weak A P₀ L a s)
    (ω : UnitSphere₃) (t : ℝ) :
    (e.insertion f).word.localSum () t + (e.wave f).word.localSum (A.eval ω) t =
    O.value a s (1,A.eval ω) t + O.value s a (1,A.eval ω) t := by
  change (∑ j, O.c j t • O.both s a (1,0) j) +
    (∑ j, O.c j t • O.both s a (0,A.eval ω) j) = _
  have y : ((1,A.eval ω) : ℂ × E) = (1,0) + (0,A.eval ω) := by simp
  simp only [y,value,both,map_add,LinearMap.add_apply,smul_add,Finset.sum_add_distrib]
  abel

#print axioms XuGap.WilsonTable.weak.restriction

end XuGap
