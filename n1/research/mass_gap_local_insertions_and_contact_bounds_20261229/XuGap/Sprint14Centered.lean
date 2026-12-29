import XuGap.Sprint14Torus
import Mathlib.Analysis.Normed.Module.Basic

/-! Apply Local (2) only to two ordinary rows. Apply Paired (1) only
to fixed coordinates. V can be L¹ of the complete retained Hilbert
vector with the original common normalized positive gauge-history measure. -/
namespace XuGap.Sprint14

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def full (F : Site n → Site n → V) : V := ∑ x, ∑ y, F x y

def inside (F : Site n → Site n → V) (R : ℕ) : V :=
  ∑ x, ∑ y ∈ neighbors R x, F x y

def outside (F : Site n → Site n → V) (R : ℕ) : V :=
  ∑ x, ∑ y ∈ (neighbors R x)ᶜ, F x y

omit [NormedSpace ℝ V] in
theorem complement (F : Site n → Site n → V) (R : ℕ) :
    outside F R = full F - inside F R := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  unfold inside outside full
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_add_sum_compl _ _

/-- Each single hit comes from one physical field and one equation. -/
def split (a : ℝ) (ex direct : Site n → Site n → V) (x y : Site n) : V :=
  ((a * a ^ (3/2 : ℝ))^2) • (ex x y - direct x y)

theorem splitWeight {a : ℝ} (ha : 0 < a) :
    (a * a ^ (3/2 : ℝ))^2 = a ^ (5 : ℝ) := by
  rw [mul_pow, ← Real.rpow_mul_natCast ha.le,
    show (3/2 : ℝ)*((2 : ℕ) : ℝ) = 3 by norm_num,
    show (5 : ℝ) = ((2 : ℕ) : ℝ)+3 by norm_num, Real.rpow_add ha, Real.rpow_natCast]

theorem pairPrice {a η P : ℝ} (ha : 0 < a)
    (ex direct : Site n → Site n → V)
    (he : ∀ x y, ‖ex x y‖ ≤ P * a ^ (-η))
    (hd : ∀ x y, ‖direct x y‖ ≤ P * a ^ (-η)) (x y : Site n) :
    ‖split a ex direct x y‖ ≤ 2*P * a ^ (5-η) := by
  rw [split, splitWeight ha, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (he x y) (hd x y))) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add ha]
  ring

omit [NormedSpace ℝ V] in
/-- A single fine volume and a single displacement box. -/
theorem nearCount {a d η P : ℝ} (ha : 0 < a) (hd : d = n*a) (hP : 0 ≤ P)
    (F : Site n → Site n → V) (h : ∀ x y, ‖F x y‖ ≤ P * a ^ (5 - η)) (R : ℕ) :
    ‖inside F R‖ ≤ d^4 * P * a ^ (1 - η) * ((2*R+1 : ℕ) : ℝ)^4 := by
  let price := P * a ^ (5-η)
  have hprice : 0 ≤ price := by unfold price; positivity
  have row (x : Site n) :
      ‖∑ y ∈ neighbors R x, F x y‖ ≤ ((2*R+1 : ℕ) : ℝ)^4 * price := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun y _ => h x y)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast neighborCount R x) hprice
  unfold inside
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => row x))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, physicalCount ha hd]
  unfold price
  rw [show (1 - η) = (-4 : ℝ) + (5 - η) by ring, Real.rpow_add ha]
  ring

omit [NormedSpace ℝ V] in
/-- The total uses the *unmasked* Local estimate. The complementary term
is obtained by the signed subtraction before taking any norm. -/
theorem nearFar {a d η δ P L : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : d = n*a)
    (hδ : δ ≤ 1/4) (hP : 0 ≤ P) (F : Site n → Site n → V)
    (h : ∀ x y, ‖F x y‖ ≤ P * a ^ (5 - η))
    (hL : ‖full F‖ ≤ L * a ^ (4/5 - η)) :
    ‖inside F (radius a δ)‖ ≤ 81*d^4*P * a ^ (4*δ - η) ∧
    ‖outside F (radius a δ)‖ ≤ L * a ^ (4/5 - η) + 81*d^4*P * a ^ (4*δ - η) := by
  have b := (nearCount ha hd hP F h (radius a δ)).trans
    (mul_le_mul_of_nonneg_left (radiusCost ha ha' hδ) (by positivity))
  have hi : ‖inside F (radius a δ)‖ ≤ 81*d^4*P * a ^ (4*δ - η) := by
    refine b.trans_eq ?_
    rw [show 4*δ - η = (1 - η) + (4*δ - 1) by ring, Real.rpow_add ha]
    ring
  refine ⟨hi, ?_⟩
  rw [complement]
  exact (norm_sub_le _ _).trans (add_le_add hL hi)

/-- Local applies separately to each ordered assignment, with both
site sums intact. The fixed-coordinate hypothesis is on unscaled slots. -/
theorem balancedSplit {a d η P L : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hd : d = n*a) (hP : 0 ≤ P) (ex direct : Site n → Site n → V)
    (he : ∀ x y, ‖ex x y‖ ≤ P * a ^ (-η))
    (hf : ∀ x y, ‖direct x y‖ ≤ P * a ^ (-η))
    (le : ‖full (fun x y => (a ^ (5 : ℝ)) • ex x y)‖ ≤ L * a ^ (4/5 - η))
    (lf : ‖full (fun x y => (a ^ (5 : ℝ)) • direct x y)‖ ≤ L * a ^ (4/5 - η)) :
    let S := split a ex direct
    let R := ⌊a ^ (19/20 : ℝ) / a⌋₊
    ‖full S‖ ≤ 2*L * a ^ (4/5 - η) ∧
    ‖inside S R‖ ≤ 162*d^4*P * a ^ (4/5 - η) ∧
    ‖outside S R‖ ≤ (2*L + 162*d^4*P) * a ^ (4/5 - η) := by
  have total : ‖full (split a ex direct)‖ ≤ 2*L * a ^ (4/5 - η) := by
    simp only [full, split, splitWeight ha, smul_sub, Finset.sum_sub_distrib]
    exact ((norm_sub_le _ _).trans (add_le_add le lf)).trans_eq (by ring)
  have b := nearFar ha ha' hd (δ := 1/5) (by norm_num) (by positivity)
    _ (pairPrice ha ex direct he hf) total
  rw [show (4 : ℝ)*(1/5) = 4/5 by norm_num,
      show radius a (1/5) = ⌊a ^ (19/20 : ℝ) / a⌋₊ by
        unfold radius; rw [show (3/4 : ℝ)+1/5 = 19/20 by norm_num]] at b
  exact ⟨total, b.1.trans_eq (by ring), b.2.trans_eq (by ring)⟩

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.complement
#print axioms XuGap.Sprint14.splitWeight
#print axioms XuGap.Sprint14.pairPrice
#print axioms XuGap.Sprint14.nearCount
#print axioms XuGap.Sprint14.nearFar
#print axioms XuGap.Sprint14.balancedSplit
