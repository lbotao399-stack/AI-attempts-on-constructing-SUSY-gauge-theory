import RatioSupport.Cover

/-! Factor the length and jump weight through the actual ordered recurrence, retaining the terminal Gram step and both endpoint occurrences. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}

def separation (cell : G → Site m) (i j : G) : ℝ := nativeSupDist (cell i) (cell j)

def walk (cell : G → Site m) (u σ : ℝ) (i : G) (l : List G) : ℝ :=
  Real.exp ((i::l).length*u + σ/4 * jumps cell i l)

theorem first (i : G) (u σ : ℝ) : walk cell u σ i [] = Real.exp u := by
  simp [walk,jumps]

theorem advance (i k : G) (l : List G) (u σ : ℝ) :
    walk cell u σ i (k::l) = Real.exp (u + σ/4 * separation cell i k) * walk cell u σ k l := by
  rw [walk,walk,← Real.exp_add,jumps,separation]
  congr 1
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem paid (i k : G) (u σ a : ℝ) :
    Real.exp (u + σ/4 * separation cell i k) * decay (separation cell) (σ/2) a i k =
      decay (separation cell) (σ/4) (Real.exp u * a) i k := by
  simp only [decay]
  rw [mul_left_comm,← Real.exp_add,mul_comm (Real.exp u) a,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem ordered (i j : G) (l : List G) (u σ a b : ℝ) :
    let d := separation cell
    walk cell u σ i (l++[j]) *
      actualRatioChain (decay d (σ/2) a) (-decay d (σ/2) b) i j l =
    Real.exp u * actualRatioChain (decay d (σ/4) (Real.exp u*a))
      (-decay d (σ/4) (Real.exp u*b)) i j l := by
  dsimp only
  induction l generalizing i with
  | nil =>
    rw [List.nil_append,advance,first,actualRatioChain,actualRatioChain,mul_comm _ (Real.exp u),
      mul_assoc,paid]
  | cons k l ih =>
    rw [List.cons_append,advance,RatioWords.step,RatioWords.step,mul_mul_mul_comm,paid,ih]
    ring

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.separation
#print axioms XuGap.RatioSupport.walk
#print axioms XuGap.RatioSupport.first
#print axioms XuGap.RatioSupport.advance
#print axioms XuGap.RatioSupport.paid
#print axioms XuGap.RatioSupport.ordered
