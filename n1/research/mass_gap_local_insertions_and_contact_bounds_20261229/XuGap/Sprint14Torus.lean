import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic four-dimensional counting. Near is an actual sup-distance
cut in fine units, including the seam. No separation assumptions. -/
namespace XuGap.Sprint14

abbrev Site (n : ℕ) := Fin 4 → Fin n

/-- The three possible lifts of the second coordinate. -/
def close (n R i j : ℕ) : Prop :=
  (i ≤ j + R ∧ j ≤ i + R) ∨ n + i ≤ j + R ∨ n + j ≤ i + R

def near {n : ℕ} (R : ℕ) (x y : Site n) : Prop :=
  ∀ k, close n R (x k).val (y k).val

open scoped Classical in
noncomputable def neighbors {n : ℕ} (R : ℕ) (x : Site n) : Finset (Site n) :=
  Finset.univ.filter (near R x)

def digit (n R i j : ℕ) : ℕ :=
  if i > j+R then n+j+R-i else if j > i+R then j+R-n-i else j+R-i

theorem digit_lt {n R : ℕ} (i j : Fin n) (h : close n R i.val j.val) :
    digit n R i.val j.val < 2*R+1 := by
  unfold close at h
  unfold digit
  split_ifs <;> omega

theorem digit_inj {n R : ℕ} (i j k : Fin n)
    (hj : close n R i.val j.val) (hk : close n R i.val k.val)
    (e : digit n R i.val j.val = digit n R i.val k.val) : j = k := by
  apply Fin.ext
  unfold close at hj hk
  unfold digit at e
  split_ifs at e <;> omega

theorem neighborCount {n : ℕ} (R : ℕ) (x : Site n) :
    (neighbors R x).card ≤ (2*R+1)^4 := by
  classical
  let code : Site n → Fin 4 → Fin (2*R+1) := fun y k =>
    if h : near R x y then ⟨_, digit_lt (x k) (y k) (h k)⟩ else 0
  have inj : Set.InjOn code (neighbors R x : Set (Site n)) := by
    intro y hy z hz he
    have h : near R x y := (Finset.mem_filter.mp hy).2
    have g : near R x z := (Finset.mem_filter.mp hz).2
    funext k
    apply digit_inj (x k) (y k) (z k) (h k) (g k)
    simpa [code, h, g] using congrArg Fin.val (congrFun he k)
  have bound := Finset.card_le_card_of_injOn (t := Finset.univ) code
    (fun _ _ => Finset.mem_univ _) inj
  simpa [Fintype.card_fun] using bound

theorem siteCount (n : ℕ) : Fintype.card (Site n) = n^4 := by
  simp [Site, Fintype.card_fun]

/-- Exact volume, including its orientation as an inverse fourth power. -/
theorem physicalCount {n : ℕ} {a d : ℝ} (ha : 0 < a) (hd : d = n*a) :
    (Fintype.card (Site n) : ℝ) = d^4 * a ^ (-4 : ℝ) := by
  rw [siteCount, hd, Nat.cast_pow, mul_pow, Real.rpow_neg ha.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha.ne'), mul_one]

noncomputable def radius (a δ : ℝ) := ⌊a ^ (3/4 + δ) / a⌋₊

/-- Measured in lattice units. The floor can only reduce the volume. -/
theorem radiusCost {a δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hδ : δ ≤ 1/4) :
    (((2*radius a δ + 1 : ℕ) : ℝ))^4 ≤ 81 * a ^ (4*δ-1) := by
  have step : a ^ (3/4 + δ) / a = a ^ (δ - 1/4) := by
    rw [show δ - 1/4 = 3/4 + δ - 1 by ring, Real.rpow_sub ha, Real.rpow_one]
  have low : 1 ≤ a ^ (δ - 1/4) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ha ha' (sub_nonpos.mpr hδ)
  have high : (radius a δ : ℝ) ≤ a ^ (δ - 1/4) := by
    unfold radius
    rw [step]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ (3 * a ^ (δ - 1/4))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast ha.le,
        show (δ - 1/4) * ((4 : ℕ) : ℝ) = 4*δ-1 by push_cast; ring]
      norm_num

end XuGap.Sprint14

#print axioms XuGap.Sprint14.digit_lt
#print axioms XuGap.Sprint14.digit_inj
#print axioms XuGap.Sprint14.neighborCount
#print axioms XuGap.Sprint14.siteCount
#print axioms XuGap.Sprint14.physicalCount
#print axioms XuGap.Sprint14.radiusCost
