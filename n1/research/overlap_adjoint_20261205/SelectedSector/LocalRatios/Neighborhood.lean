import LocalRatios.Descend

/-! The same finite neighborhood is used for local agreement, vanishing and propagation of the window formulas. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851
variable {G : Type} {m r : ℕ} [NeZero m] (π : G → Site m)
    {i j k : G} {a b : ℕ}

def near (π : G → Site m) (r : ℕ) (i j : G) := nativeSupDist (π i) (π j) ≤ r

theorem same (i : G) (r : ℕ) : near π r i i := by simp [near,distance_self]

theorem reverse (p : near π r i j) : near π r j i := (distance_reverse _ _).trans p

theorem plus (p : near π a i j) (q : near π b j k) : near π (a+b) i k :=
  (distance_add _ _ _).trans (Nat.add_le_add p q)

theorem mono (p : near π a i j) (h : a ≤ b) : near π b i j := Nat.le_trans p h

def Range (π : G → Site m) (r : ℕ) (A : Matrix G G ℝ) :=
  ∀ i j, ¬ near π r i j → A i j = 0

def Windows (π : G → Site m) (r : ℕ) (O : NativeWindowRoster G) :=
  ∀ i j, j ∈ O.patch i → near π r i j

def Agree (π : G → Site m) (r : ℕ) (A A' : Matrix G G ℝ) (i : G) :=
  ∀ k, near π r i k → ∀ z, A k z = A' k z

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.near
#print axioms XuGap.LocalRatios.same
#print axioms XuGap.LocalRatios.reverse
#print axioms XuGap.LocalRatios.plus
#print axioms XuGap.LocalRatios.mono
#print axioms XuGap.LocalRatios.Range
#print axioms XuGap.LocalRatios.Windows
#print axioms XuGap.LocalRatios.Agree
