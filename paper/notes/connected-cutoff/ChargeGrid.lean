import ChargeCAR

/-! # Spatial cubical packing of compactly supported odd words -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper
open scoped SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Word" => List (Field × 𝓢(Space,ℂ))

def chargeGrid (L : ℝ) {m : ℕ} (i : Fin 3 → Fin m) : Space :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin 3 => (4*L+1)*((i j).val:ℝ)) 0 : Fin 4 → ℝ)

theorem chargeGrid_time (L : ℝ) {m : ℕ} (i : Fin 3 → Fin m) : chargeGrid L i 3 = 0 := by
  rfl

theorem chargeGrid_space (L : ℝ) {m : ℕ} (i : Fin 3 → Fin m) (j : Fin 3) :
    chargeGrid L i j.castSucc = (4*L+1)*((i j).val:ℝ) := by
  simp [chargeGrid]

theorem chargeGrid_norm (L : ℝ) {m : ℕ} (i : Fin 3 → Fin m) :
    ‖chargeGrid L i‖^2 ≤ 3 * (4*L+1)^2 * (m:ℝ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc,
    show chargeGrid L i (Fin.last 3) = 0 from chargeGrid_time _ _,zero_pow (by decide : 2 ≠ 0),
    add_zero]
  refine le_trans (Finset.sum_le_sum (g:=fun _ : Fin 3 => (4*L+1)^2 * (m:ℝ)^2)
    (fun j _ => ?_)) ?_
  · rw [chargeGrid_space,mul_pow]
    exact mul_le_mul_of_nonneg_left (by gcongr; exact (i j).isLt.le) (sq_nonneg _)
  · simp [mul_assoc]

theorem compact_word_radius (w : Word) (hw : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ w, ∀ x ∈ tsupport p.2, ‖x‖ ≤ L := by
  induction w with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons p w ih =>
    obtain ⟨L,hL,h⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    obtain ⟨C,hC⟩ := (hw p (by simp)).exists_bound_of_continuousOn (f:=id) continuousOn_id
    refine ⟨max C L,hL.trans (le_max_right _ _),?_⟩
    intro q hq x hx
    rcases List.mem_cons.mp hq with rfl|hq
    · exact (hC x hx).trans (le_max_left _ _)
    · exact (h q hq x hx).trans (le_max_right _ _)

private theorem charge_spatial_strict {x y : Space} {j : Fin 3}
    (h : |x 3 - y 3| < |x j.castSucc - y j.castSucc|) : lorentzForm (x-y) (x-y) < 0 := by
  have hi (i : Fin 3) : metric i.castSucc = -1 :=
    if_neg (by fin_cases i <;> decide : i.castSucc ≠ (3:Fin 4))
  have he : metric (Fin.last 3) = 1 := if_pos rfl
  have ha := (sq_lt_sq.mpr h).trans_le
    (Finset.single_le_sum (f:=fun i : Fin 3 => (x i.castSucc-y i.castSucc)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  change lorentzForm (fun i => x i - y i) (fun i => x i - y i) < 0
  rw [lorentzForm,Fin.sum_univ_castSucc]
  simp only [hi,he,neg_mul,← sq,Finset.sum_neg_distrib,one_mul]
  change -(∑ i : Fin 3, (x i.castSucc-y i.castSucc)^2) + (x 3-y 3)^2 < 0
  linarith only [ha]

private theorem charge_grid_far {m : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {i k : Fin 3 → Fin m} (hne : i ≠ k)
    {x y : Space} (hx : ‖x - chargeGrid L i‖ ≤ L) (hy : ‖y - chargeGrid L k‖ ≤ L) :
    lorentzForm (x-y) (x-y) < 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hj' : 1 ≤ |((i j).val:ℝ) - ((k j).val:ℝ)| := by
    rcases lt_or_gt_of_ne hj with h|h
    · have h₁ : ((i j).val:ℝ) + 1 ≤ ((k j).val:ℝ) := by exact_mod_cast (show
        (i j).val+1 ≤ (k j).val from h)
      linarith [neg_le_abs (((i j).val:ℝ)-((k j).val:ℝ))]
    · have h₁ : ((k j).val:ℝ) + 1 ≤ ((i j).val:ℝ) := by exact_mod_cast (show
        (k j).val+1 ≤ (i j).val from h)
      linarith [le_abs_self (((i j).val:ℝ)-((k j).val:ℝ))]
  have hd : 4*L+1 ≤ |chargeGrid L i j.castSucc - chargeGrid L k j.castSucc| := by
    rw [chargeGrid_space,chargeGrid_space,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*L+1)]
    exact le_mul_of_one_le_right (by positivity) hj'
  have hu (p : Fin 4) : |x p - chargeGrid L i p| ≤ L :=
    (PiLp.norm_apply_le (x - chargeGrid L i) p).trans hx
  have hv (p : Fin 4) : |y p - chargeGrid L k p| ≤ L :=
    (PiLp.norm_apply_le (y - chargeGrid L k) p).trans hy
  have ht : |x 3-y 3| ≤ 2*L := by
    have h1 := hu 3
    have h2 := hv 3
    rw [chargeGrid_time,sub_zero] at h1 h2
    linarith [abs_sub (x 3) (y 3)]
  refine charge_spatial_strict (j:=j) (ht.trans_lt ?_)
  obtain ⟨hx1,hx2⟩ := abs_le.mp (hu j.castSucc)
  obtain ⟨hy1,hy2⟩ := abs_le.mp (hv j.castSucc)
  apply lt_of_not_ge
  intro h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rcases le_abs.mp hd with h3|h3 <;> linarith

namespace IsWightman

theorem charge_grid_packing (hw : IsWightman T) (w : Word)
    (ho : chargeWordSign w = -1) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ p ∈ w, ∀ x ∈ tsupport p.2, ‖x‖ ≤ L) (m : ℕ) :
    ‖∑ i : Fin 3 → Fin m, T.poincare (chargeGrid L i) 1 (T.word w Ω)‖^2 ≤
      (m:ℝ)^3 * (‖(T.word w Ω:T.H)‖^2 + ‖(T.chargeAdjWord w Ω:T.H)‖^2) := by
  have hc : (Fintype.card (Fin 3 → Fin m) : ℝ) = (m:ℝ)^3 := by
    simp
  rw [← hc]
  refine hw.charge_odd_packing w ho Ω hΩ _ ?_
  intro i k hik p hp q hq x hx y hy
  obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
  obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
  exact charge_grid_far hL hik
    (hb p' hp' _ (chargeShift_support (chargeGrid L i) p'.2 hx))
    (hb q' hq' _ (chargeShift_support (chargeGrid L k) q'.2 hy))

end IsWightman

end
end Paper
