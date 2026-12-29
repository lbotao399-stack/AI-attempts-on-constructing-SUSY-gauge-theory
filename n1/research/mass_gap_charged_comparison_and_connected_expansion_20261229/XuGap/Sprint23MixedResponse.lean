import XuGap.Sprint23MarkedQuotient
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.FieldSimp

/-! Mixed coefficients in the logarithmic derivative of the regular intersection
gas. The number of marks is arbitrary. A mark can be supported on many polymers.
The scaling argument uses only nilpotence within a direction, never between
directions. The bound is before substitution of any small external radii. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V) (A : Finset I) (D : Finset V)

/-- Distinct-label coefficient by finite differencing. The distinguished
component of support D has already been differentiated out. -/
def mixed : List (I → R) → (I → R) → R
  | [], a => avoid X a A D
  | p :: ps, a => mixed ps (a+p) - mixed ps a

def fresh (q : I → R) : Prop := ∀ i j, q i * q j = 0

variable [NormedAlgebra ℝ R]

omit [DecidableEq V] in
theorem fresh_scale {q : I → R} (h : fresh q) (t : ℝ) : fresh (t • q) := by
  intro i j
  rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, h i j, smul_zero, smul_zero]

theorem mixed_scale (ps : List (I → R)) (hs : ∀ p ∈ ps, fresh p)
    (a q : I → R) (ha : IsUnit (gas X a A)) (hq : fresh q) (t : ℝ) :
    mixed X A D ps (a+t • q) - mixed X A D ps a =
      t • (mixed X A D ps (a+q) - mixed X A D ps a) := by
  induction ps generalizing a with
  | nil =>
    simp only [mixed]
    rw [joint_eq X a _ A D (fresh_scale hq t) ha, joint_eq X a q A D hq ha,
      joint_scale X a q A D hq]
  | cons p ps ih =>
    have hp := (gas_mark_unit X a p A (hs p (by simp)) ha).1
    have ih' := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simp only [mixed, add_right_comm a (t • q) p, add_right_comm a q p]
    rw [sub_sub_sub_comm, ih' (a+p) hp, ih' a ha, ← smul_sub, sub_sub_sub_comm
      (mixed X A D ps (a+p+q)) (mixed X A D ps (a+p))]

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem budget_add {u : ℝ} (hu : 0 ≤ u) (a b : I → R) :
    budget X u (a+b) A ≤ budget X u a A + budget X u b A := by
  unfold budget
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

omit [DecidableEq V] in
theorem budget_scale {u t : ℝ} (ht : 0 ≤ t) (q : I → R) :
    budget X u (t • q) A = t * budget X u q A := by
  unfold budget
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_assoc]

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem undo_radius {d r c v : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t*d ≤ r → t*v ≤ c) :
    v ≤ c*d/r := by
  rcases hd.eq_or_lt with h0 | hpos
  · subst d
    rw [mul_zero, zero_div]
    by_contra! hv
    have ht := h ((c+1)/v) (by positivity) (by rw [mul_zero]; exact hr.le)
    rw [div_mul_cancel₀ _ hv.ne'] at ht
    linarith
  · have ht := h (r/d) (by positivity) (le_of_eq (div_mul_cancel₀ _ hpos.ne'))
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm r] at ht
    exact (le_div_iff₀ hr).mpr ht

variable [NormOneClass R] [HasSummableGeomSeries R]
variable {X A} {u : ℝ}

omit [NormedAlgebra ℝ R] in
theorem regular_unit (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (a : I → R) (ha : ∀ x, budget X u a (hits X A x) ≤ u/8) :
    IsUnit (gas X a A) ∧ ‖avoid X a A D‖ ≤ (1+u)^D.card := by
  have h := connected_exclusion hu hu' (show (0:ℝ) ≤ 0 from le_rfl) hx ha ha
    (by intro x; simp [budget])
  exact ⟨h.1, (h.2.2 D).1⟩

/-- One radius per mark, removed immediately after that mark is extracted.
Zero budgets are allowed, including a vanishing family on the active roster. -/
theorem mixed_budget (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    {r : ℝ} (hr : 0 < r) (d : (I → R) → ℝ) (ps : List (I → R))
    (hs : ∀ q ∈ ps, fresh q ∧ 0 ≤ d q ∧ ∀ x, budget X u q (hits X A x) ≤ d q)
    (a : I → R) (ha : ∀ x, budget X u a (hits X A x) + ps.length*r ≤ u/8) :
    ‖mixed X A D ps a‖ ≤ (2/r)^ps.length * (ps.map d).prod * (1+u)^D.card := by
  induction ps generalizing a with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero] at ha
    simpa [mixed] using (regular_unit D hu hu' hx a ha).2
  | cons q ps ih =>
    obtain ⟨hq,hd,hb⟩ := hs q (by simp)
    have hs' := fun p hp => hs p (List.mem_cons_of_mem q (l := ps) hp)
    have ih' := ih hs'
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ha
    have ha' (x : V) : budget X u a (hits X A x) + ps.length*r ≤ u/8 := by
      linarith [ha x]
    have ia := (regular_unit D hu hu' hx a
      (fun x => (le_add_of_nonneg_right (show 0 ≤ (ps.length:ℝ)*r by positivity)).trans (ha' x))).1
    let C := (2/r)^ps.length * (ps.map d).prod * (1+u)^D.card
    have hC : 0 ≤ C := (norm_nonneg _).trans (ih' a ha')
    have est : ∀ t : ℝ, 0 < t → t*d q ≤ r → t*‖mixed X A D (q::ps) a‖ ≤ 2*C := by
      intro t ht ht'
      have hac (x : V) : budget X u (a+t • q) (hits X A x) + ps.length*r ≤ u/8 := by
        refine (add_le_add (budget_add X (hits X A x) hu a (t • q)) (le_refl ((ps.length:ℝ)*r))).trans ?_
        rw [budget_scale X _ ht.le]
        have hq' := (mul_le_mul_of_nonneg_left (hb x) ht.le).trans ht'
        linarith [ha x]
      simp only [mixed]
      rw [← abs_of_pos ht, ← Real.norm_eq_abs, ← norm_smul, ← mixed_scale X A D ps
        (fun p hp => (hs' p hp).1) a q ia hq t]
      exact (norm_sub_le _ _).trans ((add_le_add (ih' _ hac) (ih' _ ha')).trans_eq
        (two_mul C).symm)
    have k := undo_radius hd hr (by positivity) est
    refine k.trans_eq ?_
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, C]
    ring

end XuGap.Sprint23
#print axioms XuGap.Sprint23.mixed
#print axioms XuGap.Sprint23.fresh
#print axioms XuGap.Sprint23.fresh_scale
#print axioms XuGap.Sprint23.mixed_scale
#print axioms XuGap.Sprint23.budget_add
#print axioms XuGap.Sprint23.budget_scale
#print axioms XuGap.Sprint23.undo_radius
#print axioms XuGap.Sprint23.regular_unit
#print axioms XuGap.Sprint23.mixed_budget
