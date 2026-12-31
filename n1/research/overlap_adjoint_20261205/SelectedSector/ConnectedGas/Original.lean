import ConnectedGas.Restore
import ConnectedGas.Exponential
import CanonicalBlocks.Zero

/-! Recover the unscaled physical table with the original input coefficient and the output weight. Only a repeated word needs the zero test. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N) (u : Fin n → I)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B : ℝ}
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (sq : squareRows C.price q)
open ActualWickLetterWeight851

def original (x : Ω) (y : Finset Y) :=
  actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
    (A.read x) (C.read x) (incoming u key) y

def weighted (h : ℝ) (c : Ω → I → ℂ) (x : Ω) (i : I) :=
  (h:ℂ)^(d i) * c x i

theorem input_degree : (incoming u key).length = ∑ i, d (u i) := by
  rw [incoming,List.length_map,positions,List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  rw [List.finRange,List.map_ofFn,List.sum_ofFn]
  rfl

theorem repeated_zero (x : Ω) (y : Finset Y)
    (alt : ∀ i ∈ incoming u key, ∀ j ∈ incoming u key, C.read x i j + C.read x j i = 0)
    (bad : ¬ (incoming u key).Nodup) :
    original A C key u x y = 0 := by
  have e := CanonicalBlocks.zero_block (C.read x) (fun _ => (Finset.univ : Finset Y).toList)
    (A.read x) [] (incoming u key) [] (CanonicalBlocks.repeated _ _ bad alt) y
  simpa only [original,List.nil_append,List.append_nil] using e

include ha hh hs o p sq in
theorem original_sum (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
    (zero : ¬ (incoming u key).Nodup → original A C key u x y = 0) :
    HasSum (fun τ : perVertex A C k key u s q h =>
      ordered A C k key (weighted (d := d) h c) (atWord A C k key u τ) x y)
      ((h:ℂ)^y.card * ((∏ i, c x (u i)) * original A C key u x y / (n.factorial:ℂ))) := by
  have r := recover_read A C k key u ha hh hs o p sq x y
  have w : (h:ℂ)^(incoming u key).length *
      (if (incoming u key).Nodup then plain A C key u h x y else 0) =
      (h:ℂ)^y.card * original A C key u x y := by
    split
    · exact actualTableLetterWeight _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hh.ne')
    · rename_i bad
      rw [zero bad,mul_zero,mul_zero]
  have v := (r.mul_left (∏ i, weighted (d := d) h c x (u i))).div_const (n.factorial:ℂ)
  refine Eq.mp (congrArg (HasSum (fun τ : perVertex A C k key u s q h =>
    ordered A C k key (weighted (d := d) h c) (atWord A C k key u τ) x y)) ?_) v
  simp only [weighted, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← input_degree key u]
  rw [mul_right_comm, w]
  ring

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.original
#print axioms XuGap.ConnectedGas.weighted
#print axioms XuGap.ConnectedGas.input_degree
#print axioms XuGap.ConnectedGas.repeated_zero
#print axioms XuGap.ConnectedGas.original_sum
