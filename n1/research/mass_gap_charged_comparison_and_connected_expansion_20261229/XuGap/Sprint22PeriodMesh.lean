import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four periodic coordinates have exactly the product type of
`ActualFiniteSU2OverlapU01.Site`. A winding witness is allowed independently
on each axis. No short-lift condition, phase choice or covariance is used. -/
noncomputable section
namespace XuGap.Sprint22

abbrev Site (p : ℕ) := Fin p × Fin p × Fin p × Fin p

/-- A root coordinate lifted by an arbitrary number of whole periods
comes within the physical support radius of a point in the fixed box. -/
def NearAxis {p : ℕ} (m B C n : ℕ) (x : Fin p) : Prop :=
  ∃ (k : ℤ) (y : ℝ), |y| ≤ B ∧
    |(((x.val : ℤ) + k * (p : ℤ) : ℤ) : ℝ) / m - y| ≤ (C : ℝ) * (1 + n)

def Near {p : ℕ} (m B C n : ℕ) (o : Site p) : Prop :=
  NearAxis m B C n o.1 ∧ NearAxis m B C n o.2.1 ∧
  NearAxis m B C n o.2.2.1 ∧ NearAxis m B C n o.2.2.2

def residue (p : ℕ) [NeZero p] (z : ℤ) : Fin p :=
  ⟨(z % (p : ℤ)).toNat, by
    have hp : 0 < (p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have := Int.emod_lt_of_pos z hp
    omega⟩

theorem residue_lift {p : ℕ} [NeZero p] (x : Fin p) (k : ℤ) :
    residue p (x.val + k * (p : ℤ)) = x := by
  apply Fin.ext
  have hx : (x.val : ℤ) < p := by exact_mod_cast x.isLt
  change ((x.val + k * (p : ℤ)) % p).toNat = x.val
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hx, Int.toNat_natCast]

def axis (p : ℕ) [NeZero p] (r : ℕ) : Finset (Fin p) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (residue p)

theorem axis_card (p : ℕ) [NeZero p] (r : ℕ) :
    (axis p r).card ≤ 2 * r + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem axis_mem {p : ℕ} [NeZero p] {m B C n : ℕ} (hm : 0 < m)
    {x : Fin p} (hx : NearAxis m B C n x) :
    x ∈ axis p ((B + C) * m * (1 + n)) := by
  obtain ⟨k,y,hy,h⟩ := hx
  let z := (x.val : ℤ) + k * (p : ℤ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : |(z : ℝ) / m| ≤ (B + (C : ℝ)) * (1 + n) := by
    calc
      _ = |((z : ℝ) / m - y) + y| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ (C : ℝ) * (1 + n) + B := add_le_add h hy
      _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (B : ℝ) * n by positivity]
  rw [abs_div, abs_of_pos hm', div_le_iff₀ hm'] at ha
  have hz : |z| ≤ (((B + C) * m * (1 + n) : ℕ) : ℤ) := by
    have hb : |(z : ℝ)| ≤ (((B + C) * m * (1 + n) : ℕ) : ℝ) := by
      push_cast
      rwa [mul_right_comm (B + (C : ℝ))] at ha
    exact_mod_cast hb
  exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr (abs_le.mp hz), residue_lift x k⟩

def box (p : ℕ) [NeZero p] (r : ℕ) : Finset (Site p) :=
  let A := axis p r
  A ×ˢ (A ×ˢ (A ×ˢ A))

theorem near_mem {p : ℕ} [NeZero p] {m B C n : ℕ} (hm : 0 < m)
    {o : Site p} (h : Near m B C n o) :
    o ∈ box p ((B + C) * m * (1 + n)) :=
  Finset.mem_product.mpr ⟨axis_mem hm h.1, Finset.mem_product.mpr
    ⟨axis_mem hm h.2.1, Finset.mem_product.mpr
      ⟨axis_mem hm h.2.2.1, axis_mem hm h.2.2.2⟩⟩⟩

/-- Physical counting before projection. In particular, no factor of
`p / m` occurs even for radii larger than the circumference. -/
theorem box_card (p : ℕ) [NeZero p] {m : ℕ} (hm : 0 < m) (B C n : ℕ) :
    (box p ((B + C) * m * (1 + n))).card ≤
      (2 * (B + C) + 1) ^ 4 * m ^ 4 * (1 + n) ^ 4 := by
  let r := (B + C) * m * (1 + n)
  have h : (axis p r).card ≤ (2 * (B + C) + 1) * m * (1 + n) := by
    refine (axis_card p r).trans ?_
    have hmn : 1 ≤ m * (1 + n) := Nat.mul_pos hm (by omega)
    unfold r
    nlinarith
  simp only [box, Finset.card_product]
  rw [← mul_pow, ← mul_pow]
  exact (show (axis p r).card * ((axis p r).card * ((axis p r).card * (axis p r).card)) =
    (axis p r).card ^ 4 by ring).le.trans (Nat.pow_le_pow_left h _)

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.residue_lift
#print axioms XuGap.Sprint22.axis_card
#print axioms XuGap.Sprint22.axis_mem
#print axioms XuGap.Sprint22.near_mem
#print axioms XuGap.Sprint22.box_card
