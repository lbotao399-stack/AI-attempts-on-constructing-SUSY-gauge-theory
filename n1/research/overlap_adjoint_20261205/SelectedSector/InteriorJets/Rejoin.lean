import InteriorJets.Array

/-! For a fixed ordered derivative the signed sum of the guarded branches is exactly the unsplit derivative, including order zero. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J T Seed E : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    {chart : Set (ι → ℝ)} (Z : chart → E → ι → ℝ) (x : E)
    (dz : ∀ z, ContDiff ℝ K (Z z)) (mz : ∀ y, Measurable (fun z => Z z y))
    (center : ∀ z, Z z x = z.val)
    {Y : Type} [Fintype Y] (f : Y → chart → E → ℂ)
    (df : ∀ y z, ContDiff ℝ K (f y z)) (mf : ∀ y u, Measurable (fun z => f y z u))
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

omit [Fintype Y] in
include pr lo hi dz df hm in
theorem rejoin (y : Y) (z : chart) :
    (∑ p, entry coord blocked g Z x f v R d p y z) =
      iteratedFDeriv ℝ m (f y z) x v := by
  have lt := (one_mul R).symm.trans_lt (mul_lt_mul_of_pos_right lo pr)
  have lt' := mul_lt_mul_of_pos_right hi pr
  let h := split coord blocked g R d (Z z) (f y z)
  have eq : (fun u => ∑ p, h p u) = f y z := by
    funext u
    exact Guarded.join blocked g
      (fun j w => radial coord (2*R) (8*R) j (Z z w))
      (fun j w => radial coord R (d*R) j (Z z w))
      u (fun j => Guarded.inside coord j _ pr lt lt') (f y z u)
  have dd (p : picks g) (_ : p ∈ Finset.univ) : ContDiff ℝ m (h p) :=
    (split_smooth (R := R) (d := d) coord blocked g _ (dz z) _ (df y z) p).of_le
      (by exact_mod_cast hm)
  have step := congrArg (fun t : E → E [×m]→L[ℝ] ℂ => t x v) (iteratedFDeriv_sum dd)
  simp only [eq,Finset.sum_apply,sum_apply] at step
  exact step.symm

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.rejoin
