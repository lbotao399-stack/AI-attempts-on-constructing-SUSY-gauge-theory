import ConnectedGas.Original
import ConnectedGas.Unrestricted

/-! Group the absolutely summable decorated words first by their undressed ordered indices. This is a bijection even at order zero. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B : ℝ}
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (sq : squareRows C.price q)

def disintegrate (n : ℕ) (s q h : ℝ) :
    (Σ u : Fin n → I, perVertex A C k key u s q h) ≃
      (Fin n → PhysicalKeys.roster A C k key s q h) where
  toFun z := atWord A C k key z.1 z.2
  invFun t := ⟨fun i => (t i).1,fun i => (t i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include ha hh hs o p sq in
theorem sum_fibers (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
    (zero : ∀ u : Fin n → I, ¬ (incoming u key).Nodup → original A C key u x y = 0)
    (sm : Summable (fun t : Fin n → PhysicalKeys.roster A C k key s q h =>
      ordered A C k key (weighted (d := d) h c) t x y)) :
    HasSum (fun u : Fin n → I =>
      (h:ℂ)^y.card * ((∏ i, c x (u i)) * original A C key u x y / (n.factorial:ℂ)))
      (∑' t : Fin n → PhysicalKeys.roster A C k key s q h,
        ordered A C k key (weighted (d := d) h c) t x y) := by
  have e := (disintegrate A C k key n s q h).hasSum_iff.mpr sm.hasSum
  exact e.sigma (fun u => original_sum A C k key u ha hh hs o p sq c x y (zero u))

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.disintegrate
#print axioms XuGap.ConnectedGas.sum_fibers
