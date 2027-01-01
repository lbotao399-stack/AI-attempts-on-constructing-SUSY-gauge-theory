import MayerSeries.Absolute

/-! A bijection with the original list labels. Length is recovered from the retained tail, repetitions included. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
variable {G I : Type}

def read : I ⊕ (Σ n : ℕ, I × I × G × (Fin n → G)) → RatioLabel G I
  | .inl i => .linear i
  | .inr ⟨_,i,k,x,f⟩ => .quadratic i k x (List.ofFn f)

theorem bijective : Function.Bijective (read (G:=G) (I:=I)) := by
  constructor
  · rintro (i|⟨n,i,k,x,f⟩) (j|⟨m,j,l,y,h⟩) e
    · simpa [read] using e
    · cases e
    · cases e
    simp only [read,RatioLabel.quadratic.injEq] at e
    obtain ⟨rfl,rfl,rfl,e⟩ := e
    have eq := congrArg List.length e
    simp only [List.length_ofFn] at eq
    subst m
    rw [List.ofFn_injective e]
  intro q
  cases q with
  | linear i => exact ⟨.inl i,rfl⟩
  | quadratic i k x l =>
    exact ⟨.inr ⟨l.length,i,k,x,l.get⟩,by simp [read]⟩

def roster : I ⊕ (Σ n : ℕ, I × I × G × (Fin n → G)) ≃ RatioLabel G I :=
  Equiv.ofBijective read bijective

theorem countable [Fintype G] [Fintype I] : Countable (RatioLabel G I) :=
  Function.Surjective.countable (roster (G:=G) (I:=I)).surjective

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.read
#print axioms XuGap.MayerSeries.bijective
#print axioms XuGap.MayerSeries.roster
#print axioms XuGap.MayerSeries.countable
