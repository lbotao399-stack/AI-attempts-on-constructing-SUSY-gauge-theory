import XuGap.Sprint09Cofactor
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-!
Sharp positive height bins of the fine overlap. Summation is over the complete
complex eigenspace, four coordinates for each expanded quartet. We keep both
orientations of each active endpoint and all four unitary phase multipliers.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset

/-- Physical boundary values are multiplied by a, including the fixed outer cut. -/
def grid (a δ : ℝ) (G : Finset ℝ) : Finset ℝ := insert (a*δ) (G.image (a * ·))

def crosses (B : Finset ℝ) (c d : ℝ) : Prop :=
  ∃ b ∈ B, (c ≤ b ∧ b < d) ∨ (d ≤ b ∧ b < c)

/-- A rational-width collar, closed at both ends. -/
def strip (B : Finset ℝ) (κ c : ℝ) : Prop :=
  ∃ b ∈ B, (1-κ)*c ≤ (1+κ)*b ∧ (1-κ)*b ≤ (1+κ)*c

def near (κ t u : ℝ) : Prop := |t-u| < κ * Real.sqrt (t^2 + u^2)

theorem near_symm {κ t u : ℝ} (h : near κ t u) : near κ u t := by
  unfold near at *
  rwa [abs_sub_comm, add_comm]

theorem near_radius {κ t u : ℝ} (hk : 0 ≤ κ) (h : near κ t u) :
    (1-κ) * |u| ≤ (1+κ) * |t| := by
  have hs : Real.sqrt (t^2+u^2) ≤ |t|+|u| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_abs t, sq_abs u, mul_nonneg (abs_nonneg t) (abs_nonneg u)]
  have hd := abs_sub_abs_le_abs_sub u t
  rw [abs_sub_comm u t] at hd
  unfold near at h
  linarith only [hd, h, mul_le_mul_of_nonneg_left hs hk]

variable {ι : Type*}

theorem near_height (x : Spectrum ι) {i j : ι} {κ t u q : ℝ}
    (hk : 0 ≤ κ) (hq : 0 < q)
    (ht : |t| * x.c i = q * x.s i) (hu : |u| * x.c j = q * x.s j)
    (h : near κ t u) : (1-κ) * x.c i ≤ (1+κ) * x.c j := by
  by_cases hh : x.c i ≤ x.c j
  · linarith only [hh, mul_nonneg hk (x.hc i), mul_nonneg hk (x.hc j)]
  have hlt : x.c j < x.c i := lt_of_not_ge hh
  have hs : x.s i < x.s j := by
    apply (sq_lt_sq₀ (x.hs i) (x.hs j)).mp
    linarith only [x.circle i, x.circle j, (sq_lt_sq₀ (x.hc j) (x.hc i)).mpr hlt]
  have hq' := mul_lt_mul_of_pos_left hs hq
  rw [← ht, ← hu] at hq'
  have hp : 0 < |u| := by
    by_contra! hn
    exact (not_le.mpr hq') ((mul_nonpos_of_nonpos_of_nonneg hn (x.hc j)).trans
      (mul_nonneg (abs_nonneg t) (x.hc i)))
  apply le_of_mul_le_mul_left _ hp
  have h1 := mul_le_mul_of_nonneg_right (near_radius hk h) (x.hc i)
  have h2 := mul_le_mul_of_nonneg_left hq'.le (show 0 ≤ 1+κ by positivity)
  linarith only [h1, h2]

theorem edge_strip (x : Spectrum ι) {i j : ι} {κ t u q : ℝ} {B : Finset ℝ}
    (hk : 0 ≤ κ) (hk' : κ < 1) (hq : 0 < q)
    (ht : |t| * x.c i = q * x.s i) (hu : |u| * x.c j = q * x.s j)
    (h : near κ t u) (hb : crosses B (x.c i) (x.c j)) :
    strip B κ (x.c i) := by
  obtain ⟨b, hB, hcross⟩ := hb
  refine ⟨b, hB, ?_⟩
  have hm := sub_nonneg.mpr hk'.le
  have hp : 0 ≤ 1+κ := by positivity
  have hi : (1-κ) * x.c i ≤ (1+κ) * x.c i := by
    linarith only [mul_nonneg hk (x.hc i)]
  rcases hcross with ⟨hil, hjr⟩ | ⟨hjl, hir⟩
  · exact ⟨hi.trans (mul_le_mul_of_nonneg_left hil hp),
      (mul_le_mul_of_nonneg_left hjr.le hm).trans
        (near_height x hk hq hu ht (near_symm h))⟩
  · exact ⟨(near_height x hk hq ht hu h).trans (mul_le_mul_of_nonneg_left hjl hp),
      (mul_le_mul_of_nonneg_left hir.le hm).trans hi⟩

variable [Fintype ι] [DecidableEq ι]

theorem row_mass (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    (∑ j, Complex.normSq (U i j)) = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => A i i)
    (Matrix.mem_unitaryGroup_iff.mp U.property)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj] using h

theorem col_mass (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    (∑ j, Complex.normSq (U j i)) = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => A i i)
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self] using h

theorem four_phase_mass (U : Fin 4 → Matrix.unitaryGroup ι ℂ) (w : ι → ℝ) :
    (∑ ν, ∑ i, ∑ j, Complex.normSq (U ν i j) * (w i + w j)) =
      8 * ∑ i, w i := by
  have h : ∀ ν, (∑ i, ∑ j, Complex.normSq (U ν i j) * (w i + w j)) =
      (∑ i, w i) + ∑ i, w i := by
    intro ν
    simp only [mul_add, sum_add_distrib]
    congr 1
    · simp only [← sum_mul, row_mass, one_mul]
    · rw [sum_comm]
      simp only [← sum_mul, col_mass, one_mul]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

open scoped Classical

/-- The threshold aδ remains closed and all positive internal labels are frozen.
Only the actual spectrum can move. -/
def boundary (x : Spectrum ι) (a δ κ : ℝ) (G : Finset ℝ) : Finset ι :=
  univ.filter fun j => 0 < x.c j ∧ x.c j ≤ a*δ ∧ strip (grid a δ G) κ (x.c j)

abbrev Modes (ι : Type*) := ι × Fin 4

/-- Contribution of the first endpoint, with the actual massless vacuum.
The full phase read adds both endpoints, even for an oriented phase operator. -/
def endpoint (x : Spectrum ι) (t : Modes ι → ℝ) (a δ κ g : ℝ) (G : Finset ℝ)
    (i j : Modes ι) : ℝ :=
  if x.c i.1 ≤ a*δ ∧ near κ (t i) (t j) ∧ crosses (grid a δ G) (x.c i.1) (x.c j.1)
  then (g * vacuum x * t i)^2 else 0

def nearRead (x : Spectrum ι) (t : Modes ι → ℝ)
    (U : Fin 4 → Matrix.unitaryGroup (Modes ι) ℂ)
    (a δ κ g : ℝ) (G : Finset ℝ) : ℝ :=
  ∑ ν, ∑ i, ∑ j, Complex.normSq (U ν i j) *
    (endpoint x t a δ κ g G i j + endpoint x t a δ κ g G j i)

def charge (J : Finset ι) (x : Spectrum ι) (w : ℝ) (i : Modes ι) : ℝ :=
  if i.1 ∈ J then (w * mark x i.1)^2 else 0

theorem endpoint_charge (x : Spectrum ι) (t : Modes ι → ℝ)
    {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1) (hq : 0 < q)
    (hx : ∀ j, 0 < x.c j) (ht : ∀ i, |t i| * x.c i.1 = q * x.s i.1)
    (a δ g : ℝ) (G : Finset ℝ) (i j : Modes ι) :
    endpoint x t a δ κ g G i j ≤ charge (boundary x a δ κ G) x (g*q) i := by
  unfold endpoint charge
  split
  next h =>
    have hJ : i.1 ∈ boundary x a δ κ G :=
      mem_filter.mpr ⟨mem_univ _, hx _, h.1,
        edge_strip x hk hk' hq (ht i) (ht j) h.2.1 h.2.2⟩
    rw [if_pos hJ]
    have hq' : |t i| = q * x.s i.1 / x.c i.1 :=
      (eq_div_iff (hx _).ne').mpr (ht i)
    have htrace := trace_mark x i.1 (hx _).ne' q
    rw [← hq', sq_abs] at htrace
    exact le_of_eq (by
      calc
        _ = g ^ 2 * (vacuum x ^ 2 * t i ^ 2) := by ring
        _ = _ := by rw [htrace]; ring)
  next =>
    split
    · exact sq_nonneg _
    · exact le_rfl

theorem charge_sum (J : Finset ι) (x : Spectrum ι) (w : ℝ) :
    (∑ i : Modes ι, charge J x w i) = 4 * selected J w x := by
  rw [Fintype.sum_prod_type]
  simp only [charge, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← sum_filter]
  simp [selected]

/-- Exact single-spectrum bound for the full four-phase near read.
g is the square root of the unnormalized density, prior to the vacuum divisor. -/
theorem near_occupancy (x : Spectrum ι) (t : Modes ι → ℝ)
    (U : Fin 4 → Matrix.unitaryGroup (Modes ι) ℂ)
    {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1) (hq : 0 < q)
    (hx : ∀ j, 0 < x.c j) (ht : ∀ i, |t i| * x.c i.1 = q * x.s i.1)
    (a δ g : ℝ) (G : Finset ℝ) :
    nearRead x t U a δ κ g G ≤ 32 * selected (boundary x a δ κ G) (g*q) x := by
  have h := endpoint_charge x t hk hk' hq hx ht a δ g G
  calc
    _ ≤ ∑ ν, ∑ i, ∑ j, Complex.normSq (U ν i j) *
        (charge (boundary x a δ κ G) x (g*q) i + charge (boundary x a δ κ G) x (g*q) j) :=
      sum_le_sum fun _ _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (add_le_add (h i j) (h j i)) (Complex.normSq_nonneg _)
    _ = _ := by rw [four_phase_mass, charge_sum]; ring

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.near_symm
#print axioms XuGap.Sprint09.near_radius
#print axioms XuGap.Sprint09.near_height
#print axioms XuGap.Sprint09.edge_strip
#print axioms XuGap.Sprint09.row_mass
#print axioms XuGap.Sprint09.col_mass
#print axioms XuGap.Sprint09.four_phase_mass
#print axioms XuGap.Sprint09.endpoint_charge
#print axioms XuGap.Sprint09.charge_sum
#print axioms XuGap.Sprint09.near_occupancy
