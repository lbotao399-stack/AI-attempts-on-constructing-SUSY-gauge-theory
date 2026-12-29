import ApartFactor

/-!
# Unmarked excitation cost for four independently placed raw slots
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}

variable (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
variable (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

open Filter Topology

include hd h g q in
theorem twin_step (T : BandSlope d) (i l₁ : RootColor n)
    (r : stripBound d 4 (smallLetter d D) b a) (hb : 0 ≤ b) :
    stripBound d 4 (smallLetter d D) (wordRadius d D s^2*b) (twinPair T i l₁ a) := by
  have z := actual_costs hd h g d q T
  have t (i : RootColor n) (k : Fin 4) {b : ℝ} {a : State n} (r : stripBound d 4 (smallLetter d D) b a)
      (hb : 0 ≤ b) : stripBound d 4 (smallLetter d D) (wordRadius d D s*b)
      (insertField (fieldUnit i k - T.X (fieldUnit i k)) a) := by
    simpa only [wordRadius,Nat.cast_ofNat] using raw_strip z.1 z.2.1
      (raw_norm hd h g d q T _ (fieldUnit_slot i k))
      (raw_small hd h g d T _ (fieldUnit_slot i k)) r hb
  rw [sq,mul_assoc]
  exact t i 0 (t l₁ 1 r hb) (mul_nonneg (wordRadius_nonneg hd d s) hb)

include hd h g q o p len ne in
theorem twin_word (i l₁ j l₂ : RootColor n) (w : List (Source n)) :
    ‖twinRead i l₁ j l₂ (letters (initialLetter d) w (oriented Z u v))‖ ≤
      Z.D.det.re * (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 *
        (wordRadius d D s^w.length * wordSize w)) := by
  obtain ⟨T⟩ := band_slope g d q
  rw [twin_factor o p len ne T,norm_mul,reading_sign Z o,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [right_filled o,one_mul]
  have r := strip_all T _ (right_filled o) (right_clear ne) (actual_costs hd h g d q T) 4 w
  have b := wordSize_nonneg w
  have c := wordRadius_nonneg hd d s
  simp only [Nat.cast_ofNat] at r
  have a := twin_step hd h g q T j l₂ r (mul_nonneg (pow_nonneg c _) b)
  have e := twin_step hd h g q T i l₁ a (by unfold wordRadius at *; positivity)
  have al := four_allowed d p.left (graph_partner d p.left) p.right (graph_partner d p.right)
    p.un ((fieldJ_norm u).trans p.un) p.vn ((fieldJ_norm v).trans p.vn)
  refine (e (fourColumns u v) le_rfl al).trans_eq ?_
  rw [show (fourColumns u v).length = 4 by rfl]
  unfold smallLetter wordRadius
  ring

include hd h g q o p len ne in
theorem twin_sum (i l₁ j l₂ : RootColor n) (P : WordSum n) :
    ‖twinRead i l₁ j l₂ (plainAction (initialLetter d) P (oriented Z u v))‖ ≤ Z.D.det.re *
      (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 * wordCost (wordRadius d D s) P) := by
  induction P with
  | nil => simp [plainAction,wordCost,twinRead]
  | cons z P ih =>
    have y (x y : State n) : twinRead i l₁ j l₂ (z.1 • x+y) =
        z.1 * twinRead i l₁ j l₂ x + twinRead i l₁ j l₂ y := by
      simp only [twinRead,map_add,map_smul,inner_add_right,inner_smul_right]
    change ‖twinRead i l₁ j l₂ (z.1 • letters (initialLetter d) z.2 (oriented Z u v) +
        plainAction (initialLetter d) P (oriented Z u v))‖ ≤
      _ * (_ * (wordWeight (wordRadius d D s) z + wordCost (wordRadius d D s) P))
    rw [y,mul_add,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (twin_word hd h g q o p len ne i l₁ j l₂ z.2)
      (norm_nonneg _)).trans_eq ?_
    unfold wordWeight
    ring

include hd h g q o p len ne in
theorem twin_price (i l₁ j l₂ : RootColor n) (a : State n) :
    ‖twinRead i l₁ j l₂ a‖ ≤ Z.D.det.re * (zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 *
      price Z u v (wordRadius d D s) a) := by
  let c := zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4
  have e : 0 ≤ c := by unfold c; positivity
  let y := price Z u v (wordRadius d D s) a
  have t : Tendsto (fun t : ℝ => Z.D.det.re * (c*t)) (𝓝[>] y) (𝓝 (Z.D.det.re * (c*y))) :=
    ((show Continuous (fun t : ℝ => Z.D.det.re * (c*t)) by fun_prop).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨P,w,hw⟩ := near_price o p len ne a (show price Z u v (wordRadius d D s) a < r from hr)
  have m := twin_sum hd h g q o p len ne i l₁ j l₂ P
  rw [w] at m
  exact m.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le e)
    (determinant_nonnegative o))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.twin_step
#print axioms XuGap.MagneticGrid.Centered.twin_word
#print axioms XuGap.MagneticGrid.Centered.twin_sum
#print axioms XuGap.MagneticGrid.Centered.twin_price

/-!
# The full off-diagonal error fits the existing unmarked allowance
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}

variable (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
variable (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

open Filter Topology


theorem six_radius (hd : 0 ≤ D) (d : Band U B) (s : Selection) :
    6 * (wordRadius d D s^4 + 2) ≤ leadingBudget d D s localStencil ^ 2 := by
  have y : 1 ≤ wordRadius d D s := by
    unfold wordRadius wholeLetter
    linarith only [letterCost_one d.ha (complementCost_pos hd s).le]
  unfold leadingBudget
  rw [local_mass]
  nlinarith only [one_le_pow₀ y (n:=2),sq_nonneg (wordRadius d D s ^ 2)]

theorem slot_budget {e δ : ℝ} (hd : 0 ≤ D) (he : 0 ≤ e)
    (cap : remainderBudget d D s localStencil * e ≤ δ) :
    zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * wordRadius d D s^4 * (2*e) +
      2*(zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * (2*e)) ≤ (n:ℝ)⁻¹^8 * (δ/7) / 6 := by
  have r := mul_le_mul_of_nonneg_left (six_radius hd d s)
    (by positivity : 0 ≤ zeroCost D B d.A^4 * (2*e))
  unfold remainderBudget at cap
  have t : zeroCost D B d.A^4 * (2*e) * (wordRadius d D s^4+2) ≤ δ/42 := by
    linarith only [r,cap]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (n:ℝ)⁻¹^8)).trans_eq (by ring))

include hd h g q o p len ne in
theorem twin_paid {e δ : ℝ} (he : 0 ≤ e)
    (cap : remainderBudget d D s localStencil * e ≤ δ)
    (x : State n) (cost : price Z u v (wordRadius d D s) (x-oriented Z u v) ≤ 2*e)
    (i l₁ j l₂ : RootColor n) :
    ‖twinRead i l₁ j l₂ (oriented Z u v)‖ - ‖twinRead i l₁ j l₂ x‖ +
      2*(⟪plusKet n,x⟫_ℂ).re ≤ Z.D.det.re * ((n:ℝ)⁻¹^8 * (δ/7)) / 6 := by
  have a := (twin_price hd h g q o p len ne i l₁ j l₂ (x-oriented Z u v)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost (by positivity))
      (determinant_nonnegative o))
  have r : twinRead i l₁ j l₂ (x-oriented Z u v) =
      twinRead i l₁ j l₂ x - twinRead i l₁ j l₂ (oriented Z u v) := by
    simp only [twinRead,map_sub,inner_sub_right]
  rw [r,norm_sub_rev] at a
  have t := (norm_sub_norm_le _ _).trans a
  have b := (Complex.re_le_norm _).trans (vacuum_measure o p len ne hd h g q x cost)
  refine (add_le_add t (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [mul_left_comm (2:ℝ),←mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (slot_budget hd he cap) (determinant_nonnegative o)

include hd h g q o p len ne in
theorem entry_ceiling (i j : RootColor n) :
    (pairRead i j (oriented Z u v)).re ≤ Z.D.det.re *
      ((n:ℝ)⁻¹^8 * remainderBudget d D s localStencil) := by
  have a := raw_word hd h g q o p len ne i j []
  simp only [letters,LinearMap.id_apply,List.length_nil,pow_zero,wordSize,List.map_nil,
    List.prod_nil,mul_one] at a
  refine (Complex.re_le_norm _).trans (a.trans (mul_le_mul_of_nonneg_left ?_
    (determinant_nonnegative o)))
  have p₀ : wordRadius d D s^4 ≤ 14*leadingBudget d D s localStencil^2 := by
    linarith only [six_radius hd d s,sq_nonneg (wordRadius d D s^2)]
  unfold remainderBudget
  exact (mul_le_mul_of_nonneg_left p₀
    (by positivity : 0 ≤ zeroCost D B d.A^4 * (n:ℝ)⁻¹^8)).trans_eq (by ring)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.six_radius
#print axioms XuGap.MagneticGrid.Centered.slot_budget
#print axioms XuGap.MagneticGrid.Centered.twin_paid
#print axioms XuGap.MagneticGrid.Centered.entry_ceiling
