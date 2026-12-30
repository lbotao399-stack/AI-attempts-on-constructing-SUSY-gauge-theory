import ScalarCentering.Torus
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! Count translates in a fixed physical window. The estimate is independent
of the side length and remains valid for windows that cross a seam. -/
namespace ScalarCentering

variable {n : ℕ} [NeZero n] {a W : ℝ}

def residue (n : ℕ) [NeZero n] (z : ℤ) : Fin n :=
  ⟨(z % n).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast (NeZero.pos n)
    exact (Int.toNat_lt (Int.emod_nonneg _ hn.ne')).mpr (Int.emod_lt_of_pos _ hn)⟩

theorem winding (k : Fin n) (z : ℤ) : residue n (k.val + z * n) = k := by
  apply Fin.ext
  change ((k.val + z * (n : ℤ)) % n).toNat = k.val
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega),
    Int.toNat_natCast]

noncomputable def hits (n : ℕ) [NeZero n] (a W b x : ℝ) : Finset (Fin n) :=
  (Finset.Icc ⌈(b - x) / a⌉ ⌊(b + W - x) / a⌋).image (residue n)

theorem hits_mem (ha : 0 < a) {b x : ℝ} (k : Fin n) (z : ℤ)
    (hz : x + (k : ℝ) * a + z * (n * a) ∈ Set.Icc b (b + W)) :
    k ∈ hits n a W b x := by
  refine Finset.mem_image.mpr ⟨k.val + z * n, ?_, winding k z⟩
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ ha, le_div_iff₀ ha]
  push_cast
  constructor <;> linarith [hz.1, hz.2]

theorem hits_measure (ha : 0 < a) (hW : 0 ≤ W) (b x : ℝ) :
    a * ((hits n a W b x).card : ℝ) ≤ W + a := by
  let u := (b - x) / a
  let v := (b + W - x) / a
  have hsize : (hits n a W b x).card ≤ (⌊v⌋ + 1 - ⌈u⌉).toNat := by
    rw [← Int.card_Icc]
    exact Finset.card_image_le
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) ha.le)
  by_cases h : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    have hb : (⌊v⌋ : ℝ) + 1 - ⌈u⌉ ≤ v + 1 - u := by linarith [Int.floor_le v, Int.le_ceil u]
    apply le_trans (mul_le_mul_of_nonneg_left hb ha.le)
    dsimp [u, v]
    field_simp
    linarith
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero, mul_zero]
    exact add_nonneg hW ha.le

end ScalarCentering

#print axioms ScalarCentering.winding
#print axioms ScalarCentering.hits_mem
#print axioms ScalarCentering.hits_measure
