import LocalRatios.Chain

/-! Two active masks can have different sizes. Only the rows incident to a chosen coordinate and the neighboring masks enter its completed Gram row. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link Config)
open PhysicalWindows (Coordinate possible activeSet held keep parents)
open ActualSelectedGramWindowBinding851 Sprint19
variable {n m r : ℕ} [NeZero m] {I J F : Type}
    {W : Sprint19.Windows I (Coordinate n)} {Z : Sprint19.Windows J (Coordinate n)}
    {X Y : Rows (Coordinate n) F} {read : F → Finset (Link n)}
    {a b : Coordinate n} {f : F}
    (π : Coordinate n → Site m)

def Width (π : Coordinate n → Site m) (r : ℕ) (read : F → Finset (Link n)) :=
  ∀ f : F, ∀ i j : Coordinate n, i.1 ∈ read f → j.1 ∈ read f → near π r i j

theorem missing (p : possible X read) (h : a.1 ∉ read f) :
    W.coeff X f a = 0 := by
  simp [Sprint19.Windows.coeff,p _ _ h]

theorem gram_range [Fintype F] (p : possible X read) (d : Width π r read) :
    Range π r (fullSelectedGram W X) := by
  intro i j h
  have e : i ≠ j := fun u => h (u ▸ same π i _)
  rw [fullSelectedGram,if_neg (fun x => e x.2),add_zero]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases u : i.1 ∈ read f
  · rw [missing p (fun q => h (d f i j u q)),mul_zero]
  rw [missing p u,zero_mul]

def Incident (X Y : Rows (Coordinate n) F) (read : F → Finset (Link n)) (a : Coordinate n) :=
  ∀ f, a.1 ∈ read f → X.L f = Y.L f ∧ X.f f = Y.f f

variable (p : possible X read) (q : possible Y read) (d : Width π r read)
    (e : Incident X Y read a) (active : ∀ b, near π r a b → (b ∈ W.active ↔ b ∈ Z.active))

include p q d e active in
theorem entry (hf : a.1 ∈ read f) (b : Coordinate n) :
    W.coeff X f b = Z.coeff Y f b := by
  by_cases h : b.1 ∈ read f
  · simp only [Sprint19.Windows.coeff,active b (d f a b hf h),(e f hf).1]
  rw [missing p h,missing q h]

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.Width
#print axioms XuGap.LocalRatios.missing
#print axioms XuGap.LocalRatios.gram_range
#print axioms XuGap.LocalRatios.Incident
#print axioms XuGap.LocalRatios.entry
