import WickJets.Reserve

/-! The physical occurrences, lengths and signed readings are unchanged. The spare exponential appears once on their unsigned bound and cancels from the total price. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} {α β : ℝ}

def lower (A : Entry Ω α) (h : β ≤ α) : Entry Ω β where
  Path := A.Path
  value := A.value
  length := A.length
  bound p := Real.exp ((α-β)*A.length p)*A.bound p
  len := A.len
  nn p := mul_nonneg (Real.exp_pos _).le (A.nn _)
  controls z p := (A.controls z p).trans (le_mul_of_one_le_left (A.nn _)
    (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr h) (A.len _))))
  finite := A.finite.congr (fun p => by rw [← mul_assoc,← Real.exp_add]; ring_nf)

theorem weight_eq (A : Entry Ω α) (h : β ≤ α) (p : A.Path) :
    (lower A h).weight p = A.weight p := by
  change Real.exp (β*A.length p)*(Real.exp ((α-β)*A.length p)*A.bound p) = _
  rw [← mul_assoc,← Real.exp_add,show β*A.length p+(α-β)*A.length p = α*A.length p by ring]
  rfl

def reduce (A : Paths Ω α I Y) (h : β ≤ α) : Paths Ω β I Y :=
  ⟨fun i j => lower (A.get i j) h⟩

theorem reduce_read (A : Paths Ω α I Y) (h : β ≤ α) :
    (reduce A h).read = A.read := rfl

theorem reduce_price (A : Paths Ω α I Y) (h : β ≤ α) :
    (reduce A h).price = A.price := Matrix.ext fun i j => tsum_congr (weight_eq (A.get i j) h)

theorem reduce_cap [Fintype Y] {A : Paths Ω α I Y} {s : ℝ} (h : β ≤ α)
    (cap : A.cap s) : (reduce A h).cap s := by
  intro i
  rw [Paths.row,reduce_price]
  exact cap i

end
end XuGap.WickJets
#print axioms XuGap.WickJets.lower
#print axioms XuGap.WickJets.weight_eq
#print axioms XuGap.WickJets.reduce
#print axioms XuGap.WickJets.reduce_read
#print axioms XuGap.WickJets.reduce_price
#print axioms XuGap.WickJets.reduce_cap
