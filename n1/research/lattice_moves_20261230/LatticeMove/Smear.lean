import LatticeGap.Limit
import LatticeMove.Shift

/-!
# Translations of the smeared fields

A test function moved by a lattice vector gives the moved field, as long as both supports lie strictly inside the period
box. Then no site of the support passes the seam.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap GoT
noncomputable section
namespace LatticeMove

/-- `∂^γ` commutes with translations. -/
theorem profile_shift {f g : Test} {v : E4} (h : ∀ x, g x = f (x - v)) (γ : List (Fin 4)) (x : E4) :
    profile γ g x = profile γ f (x - v) := by
  induction γ generalizing x with
  | nil => exact h x
  | cons μ γ ih =>
    change SchwartzMap.pderivCLM ℂ _ (profile γ g) x = SchwartzMap.pderivCLM ℂ _ (profile γ f) (x - v)
    rw [SchwartzMap.pderivCLM_apply, SchwartzMap.pderivCLM_apply]
    have e : (profile γ g : E4 → ℂ) = fun y => profile γ f (y - v) := funext ih
    rw [e, fderiv_comp_sub]

theorem profile_supp (γ : List (Fin 4)) (f : Test) : tsupport (profile γ f) ⊆ tsupport f := by
  induction γ with
  | nil => exact subset_rfl
  | cons μ γ ih =>
    refine subset_trans ?_ ih
    refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset ℝ (f := (profile γ f : E4 → ℂ)))
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    change SchwartzMap.pderivCLM ℂ _ (profile γ f) x = 0
    rw [SchwartzMap.pderivCLM_apply, h0]; rfl

theorem profile_zero {γ : List (Fin 4)} {f : Test} {x : E4} (h : x ∉ tsupport f) : profile γ f x = 0 :=
  image_eq_zero_of_nmem_tsupport fun q => h (profile_supp γ f q)

variable {tr : Trajectory}

/-- The lattice vector with integer coordinates `d`, in physical units. -/
def latticeVec (tr : Trajectory) (N : ℕ) (d : Fin 4 → ℤ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => tr.a N * d (μ - 1)

/-- The support lies strictly inside the period box. -/
def InBox (tr : Trajectory) (i : ℕ) (f : Test) : Prop := ∀ x ∈ tsupport f, ∀ μ, |x μ| < tr.side i / 2

/-- In the box a lattice coordinate is between 0 and the number of sites. -/
theorem coord_in {i N : ℕ} {c : ℤ} (h : |tr.a N * (c - (tr.size i N : ℝ) / 2)| < tr.side i / 2) :
    0 ≤ c ∧ c < tr.size i N := by
  have ha := tr.a_pos N
  rw [← tr.lattice_side i N, abs_lt] at h
  have h1 : (0 : ℝ) < c := by
    by_contra q
    push_neg at q
    nlinarith [h.1, mul_nonneg ha.le (neg_nonneg.2 q)]
  have h2 : (c : ℝ) < tr.size i N := by
    by_contra q
    push_neg at q
    nlinarith [h.2, mul_nonneg ha.le (sub_nonneg.2 q)]
  constructor
  · exact_mod_cast h1.le
  · exact_mod_cast h2

theorem pos_apply (i N : ℕ) (x : Site (tr.size i N)) (μ : Fin 4) :
    tr.pos i N x μ = tr.a N * ((coord x (μ - 1)).val - (tr.size i N : ℝ) / 2) := rfl

theorem vec_apply (N : ℕ) (d : Fin 4 → ℤ) (μ : Fin 4) : latticeVec tr N d μ = tr.a N * d (μ - 1) := rfl

/-- **The moved test function reads the moved field.** -/
theorem smear_translate (R : Renormalization tr) (i N : ℕ) (V : Label) (d : Fin 4 → ℤ) {f g : Test}
    (h : ∀ x, g x = f (x - latticeVec tr N d)) (hf : InBox tr i f) (hg : InBox tr i g) (U : Config (tr.size i N)) :
    R.smear i N V g U = (translate d).sub (R.smear i N V f ((translate d).cfg U)) := by
  set τ : Move (tr.size i N) := translate d
  have supp : ∀ x, x ∈ tsupport f → x + latticeVec tr N d ∈ tsupport g := by
    have : tsupport f ⊆ (fun x => x + latticeVec tr N d) ⁻¹' tsupport g :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h, add_sub_cancel_right]; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  have supp' : ∀ x, x ∈ tsupport g → x - latticeVec tr N d ∈ tsupport f := by
    have : tsupport g ⊆ (fun x => x - latticeVec tr N d) ⁻¹' tsupport f :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h] at hx; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  unfold Renormalization.smear
  rw [map_sum, ← Equiv.sum_comp τ.site]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]
  congr 1
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul]
  by_cases hx : ∀ μ, 0 ≤ ((coord x μ).val : ℤ) + d μ ∧ ((coord x μ).val : ℤ) + d μ < tr.size i N
  · obtain ⟨hs, hc⟩ := translate_inner hx
    have hp : tr.pos i N (τ.site x) - latticeVec tr N d = tr.pos i N x := by
      ext μ
      change tr.pos i N (τ.site x) μ - latticeVec tr N d μ = _
      rw [pos_apply, pos_apply, vec_apply]
      have : ((coord (τ.site x) (μ - 1)).val : ℝ) = (coord x (μ - 1)).val + d (μ - 1) := by exact_mod_cast hc (μ - 1)
      rw [this]; ring
    rw [profile_shift h, hp, τ.polyAt_site _ U x hs]
  · have h1 : tr.pos i N x ∉ tsupport f := fun q => hx fun μ => by
      have b := hg _ (supp _ q) (μ + 1)
      have e : (tr.pos i N x + latticeVec tr N d) (μ + 1) =
          tr.a N * (((((coord x μ).val : ℤ) + d μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N x (μ + 1) + latticeVec tr N d (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      exact coord_in b
    have h2 : tr.pos i N (τ.site x) ∉ tsupport g := fun q => hx fun μ => by
      have b := hf _ (supp' _ q) (μ + 1)
      have e : (tr.pos i N (τ.site x) - latticeVec tr N d) (μ + 1) =
          tr.a N * (((((coord (τ.site x) μ).val : ℤ) - d μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N (τ.site x) (μ + 1) - latticeVec tr N d (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      have b' := coord_in b
      have c : ((coord (τ.site x) μ).val : ℤ) = (coord x μ).val + d μ - tr.size i N * wraps _ (d μ) (coord x μ) := by
        change ((coord (shiftSite d x) μ).val : ℤ) = _
        rw [coord_shift, add_cls]
      have l := (coord x μ).isLt
      have l' := (coord (τ.site x) μ).isLt
      have w : wraps (tr.size i N) (d μ) (coord x μ) = 0 := by
        have hn : (0 : ℤ) < tr.size i N := by omega
        by_contra q0
        rcases lt_or_gt_of_ne q0 with q1 | q1
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : wraps (tr.size i N) (d μ) (coord x μ) ≤ -1) hn.le]
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : 1 ≤ wraps (tr.size i N) (d μ) (coord x μ)) hn.le]
      rw [w] at c
      omega
    rw [profile_zero h1, profile_zero h2, zero_smul, zero_smul]

end LatticeMove
