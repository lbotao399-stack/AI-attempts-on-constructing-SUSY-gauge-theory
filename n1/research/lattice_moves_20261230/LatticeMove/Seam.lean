import LatticeDag.Seam
import LatticeMove.Grid

/-!
# The leaf `SeamTranslation`: translations on the torus

All sites move by one lattice vector. A field whose support comes back into the box after `m` periods picks up the sign of its gluinos:
each gluino gets `-1` for each passage through the seam. For a field of parity `p` the product of these signs is `seamSign p m`.
-/

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap GoT LatticeDag.BoundsSplit LatticeDag.Exchange
open Filter
noncomputable section
namespace LatticeMove

namespace Move
variable {n : ℕ} [NeZero n] (τ : Move n)

omit [NeZero n] in
theorem smul_row (c : ℂ) (f : Slot n → ℂ) : c • row f = row fun i => c * f i := by
  simp only [row, Finset.smul_sum, smul_smul]

/-- The sign of one factor. -/
def factorSign (x : Site n) (p : Factor) : ℂ := if isGluino p then τ.sgn x else 1

theorem factorAt_sgn (U : Config n) (x : Site n) (p : Factor) :
    factorAt U (τ.site x) p = τ.factorSign x p • τ.sub (factorAt (τ.cfg U) x p) := by
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · simp only [factorSign, isGluino, factorAt, AlgHom.commutes, curvature_cfg, Bool.false_eq_true, if_false, one_smul]
    rw [τ.colorDiffs_cfg U ds fun y b => (curvatureCoord U y ρ σ b : ℂ)]
  · simp only [factorSign, isGluino, factorAt, sub_row, ← spinDiffs_cfg, if_true]
    rw [smul_row]
    congr 1
    funext i
    rw [conj_apply, Equiv.apply_symm_apply]
    have h1 := τ.sgn_sq (τ.slot.symm i).1
    have h2 := τ.sgn_sq x
    change spinDiffs U ds (τ.slot (x, α, a)) i = _
    change _ = τ.sgn x * (τ.sgn (τ.slot.symm i).1 * (τ.sgn x * τ.sgn (τ.slot.symm i).1 * spinDiffs U ds (τ.slot (x, α, a)) i))
    linear_combination (-(spinDiffs U ds (τ.slot (x, α, a)) i)) * h1 -
      (spinDiffs U ds (τ.slot (x, α, a)) i * (τ.sgn (τ.slot.symm i).1 * τ.sgn (τ.slot.symm i).1)) * h2

/-- The sign of a polynomial of parity `p`. -/
def parSign (x : Site n) (p : ZMod 2) : ℂ := if p = 0 then 1 else τ.sgn x

theorem parSign_add (x : Site n) (p q : ZMod 2) : τ.parSign x (p + q) = τ.parSign x p * τ.parSign x q := by
  have h := τ.sgn_sq x
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases p <;> fin_cases q <;> simp [parSign, h, t]

theorem factorSign_eq (x : Site n) (p : Factor) : τ.factorSign x p = τ.parSign x (if isGluino p then 1 else 0) := by
  unfold factorSign parSign; split <;> simp

/-- **A polynomial of parity `p` at the image of a site.** -/
theorem polyAt_sgn (a : ℝ) (U : Config n) (x : Site n) {p : ZMod 2} {P : Raw} (hP : P ∈ RawPar p) :
    polyAt a U (τ.site x) P = τ.parSign x p • τ.sub (polyAt a (τ.cfg U) x P) := by
  induction hP using Submodule.span_induction with
  | zero => simp
  | add A B _ _ h h' => rw [map_add, h, h', map_add, map_add, smul_add]
  | smul c A _ h => rw [map_smul, h, map_smul, map_smul, smul_comm]
  | mem P hP =>
    obtain ⟨l, hl, rfl⟩ := hP
    subst hl
    induction l with
    | nil => simp [LatticeGap.word, parSign]
    | cons f l ih =>
      have e : LatticeGap.word (f :: l) = FreeAlgebra.ι ℂ f * LatticeGap.word l := by simp [LatticeGap.word]
      have s : ((List.countP isGluino (f :: l) : ℕ) : ZMod 2) = (if isGluino f then 1 else 0) + (List.countP isGluino l : ZMod 2) := by
        rw [List.countP_cons, Nat.cast_add, add_comm]; split <;> simp
      rw [e, map_mul, map_mul, map_mul, ih, s, parSign_add, ← factorSign_eq]
      have h : polyAt a U (τ.site x) (FreeAlgebra.ι ℂ f) = τ.factorSign x f • τ.sub (polyAt a (τ.cfg U) x (FreeAlgebra.ι ℂ f)) := by
        simp only [polyAt, FreeAlgebra.lift_ι_apply, map_smul]
        rw [τ.factorAt_sgn, smul_comm]
      rw [h, smul_mul_smul_comm]

end Move

variable {tr : Trajectory}

/-- Integer coordinates of the total shift: the common vector and `m` periods. -/
def total (L : ℕ) (d m : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => d μ + L * m μ

/-- **The moved test function reads the moved field**, with the sign of the passages through the seam. -/
theorem smear_seam (R : Renormalization tr) (i N : ℕ) (V : Label) {p : ZMod 2} (hp : ∀ γ, R.ren i N V γ ∈ RawPar p) (d m : Fin 4 → ℤ)
    {f g : Test} (h : ∀ x, g x = f (x - latticeVec tr N (total (tr.size i N) d m))) (hf : InBox tr i f) (hg : InBox tr i g)
    (U : Config (tr.size i N)) : R.smear i N V g U = seamSign p m • (translate d).sub (R.smear i N V f ((translate d).cfg U)) := by
  set τ : Move (tr.size i N) := translate d
  set v := latticeVec tr N (total (tr.size i N) d m) with hv
  have supp : ∀ x, x ∈ tsupport f → x + v ∈ tsupport g := by
    have : tsupport f ⊆ (fun x => x + v) ⁻¹' tsupport g :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h, add_sub_cancel_right]; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  have supp' : ∀ x, x ∈ tsupport g → x - v ∈ tsupport f := by
    have : tsupport g ⊆ (fun x => x - v) ⁻¹' tsupport f :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h] at hx; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  unfold Renormalization.smear
  rw [map_sum, ← Equiv.sum_comp τ.site, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_comm (seamSign p m)]
  congr 1
  rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, smul_comm (seamSign p m)]
  have site_coord (μ : Fin 4) : ((coord (τ.site x) μ).val : ℤ) = (coord x μ).val + d μ - tr.size i N * wraps _ (d μ) (coord x μ) := by
    change ((coord (shiftSite d x) μ).val : ℤ) = _
    rw [coord_shift, add_cls]
  by_cases hx : ∀ μ, 0 ≤ ((coord x μ).val : ℤ) + total (tr.size i N) d m μ ∧ ((coord x μ).val : ℤ) + total (tr.size i N) d m μ < tr.size i N
  · have hw (μ : Fin 4) : wraps (tr.size i N) (d μ) (coord x μ) = -m μ :=
      wraps_unique (r := (coord x μ).val + total (tr.size i N) d m μ) (by unfold total; ring) (hx μ).1 (hx μ).2
    have hs : τ.parSign x p = seamSign p m := by
      have e : τ.sgn x = if Even (∑ μ, m μ) then 1 else -1 := by
        change (translate d).sgn x = _
        rw [translate_sgn]
        simp only [turnSign, hw, even_neg, Fin.prod_univ_four, Fin.sum_univ_four]
        by_cases h0 : Even (m 0) <;> by_cases h1 : Even (m 1) <;> by_cases h2 : Even (m 2) <;> by_cases h3 : Even (m 3) <;>
          simp [h0, h1, h2, h3, Int.even_add]
      unfold Move.parSign seamSign
      by_cases p0 : p = 0 <;> simp [p0, e]
    have hp' : tr.pos i N (τ.site x) - v = tr.pos i N x := by
      ext μ
      change tr.pos i N (τ.site x) μ - latticeVec tr N _ μ = _
      rw [pos_apply, pos_apply, vec_apply]
      have : ((coord (τ.site x) (μ - 1)).val : ℝ) = (coord x (μ - 1)).val + (total (tr.size i N) d m (μ - 1) : ℤ) := by
        have := site_coord (μ - 1)
        rw [hw] at this
        exact_mod_cast this.trans (by unfold total; ring)
      rw [this]; ring
    rw [profile_shift h, hp', τ.polyAt_sgn _ U x (hp γ), hs]
  · have h1 : tr.pos i N x ∉ tsupport f := fun q => hx fun μ => by
      have b := hg _ (supp _ q) (μ + 1)
      have e : (tr.pos i N x + v) (μ + 1) =
          tr.a N * (((((coord x μ).val : ℤ) + total (tr.size i N) d m μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N x (μ + 1) + latticeVec tr N _ (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      exact coord_in b
    have h2 : tr.pos i N (τ.site x) ∉ tsupport g := fun q => hx fun μ => by
      have b := hf _ (supp' _ q) (μ + 1)
      have e : (tr.pos i N (τ.site x) - v) (μ + 1) =
          tr.a N * (((((coord (τ.site x) μ).val : ℤ) - total (tr.size i N) d m μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N (τ.site x) (μ + 1) - latticeVec tr N _ (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      have b' := coord_in b
      have c := site_coord μ
      have l := (coord x μ).isLt
      have l' := (coord (τ.site x) μ).isLt
      have w : wraps (tr.size i N) (d μ) (coord x μ) + m μ = 0 := by
        have hn : (0 : ℤ) < tr.size i N := by omega
        have c' : ((coord (τ.site x) μ).val : ℤ) - total (tr.size i N) d m μ =
            (coord x μ).val - tr.size i N * (wraps _ (d μ) (coord x μ) + m μ) := by rw [c]; unfold total; ring
        rw [c'] at b'
        by_contra q0
        rcases lt_or_gt_of_ne q0 with q1 | q1
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : wraps (tr.size i N) (d μ) (coord x μ) + m μ ≤ -1) hn.le]
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : 1 ≤ wraps (tr.size i N) (d μ) (coord x μ) + m μ) hn.le]
      have c'' : ((coord x μ).val : ℤ) + total (tr.size i N) d m μ = (coord (τ.site x) μ).val := by
        rw [c]; unfold total
        linear_combination (tr.size i N : ℤ) * w
      rw [c'']; omega
    rw [profile_zero h1, profile_zero h2, zero_smul, zero_smul]

/-! ## Words -/

theorem expect_const_smul {n : ℕ} [NeZero n] (β m : ℝ) (c : ℂ) (O : Config n → Obs n) :
    expect β m (fun U => c • O U) = c * expect β m O := by
  simp only [expect, map_smul, smul_eq_mul, mul_left_comm]
  rw [MeasureTheory.integral_const_mul, mul_div_assoc]

theorem smul_list_prod {ι A : Type*} [Ring A] [Algebra ℂ A] (c : ι → ℂ) (F : ι → A) (l : List ι) :
    (l.map fun s => c s • F s).prod = (l.map c).prod • (l.map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- A word whose fields come back through the seam. -/
theorem wordVal_seam (R : Renormalization tr) (i N : ℕ) (d : Fin 4 → ℤ) {ι : Type*} (w : List ι) (s t : ι → Mark) (p : ι → ZMod 2)
    (m : ι → Fin 4 → ℤ) (hp : ∀ r ∈ w, ∀ γ, R.ren i N (s r).1 γ ∈ RawPar (p r))
    (h : ∀ r ∈ w, t r = shiftM (latticeVec tr N (total (tr.size i N) d (m r))) (s r))
    (hf : ∀ r ∈ w, InBox tr i (s r).2) (hg : ∀ r ∈ w, InBox tr i (t r).2) :
    wordVal R 0 i N (w.map t) = (w.map fun r => seamSign (p r) (m r)).prod * wordVal R 0 i N (w.map s) := by
  unfold wordVal
  conv_rhs => rw [← (translate d).expect_move, ← expect_const_smul]
  congr 1
  funext U
  unfold wordObs
  rw [map_list_prod, List.map_map, List.map_map, List.map_map, ← smul_list_prod]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have e1 : (t r).1 = (s r).1 := by rw [h r hr]; rfl
  have e2 : ∀ x, (t r).2 x = (s r).2 (x - latticeVec tr N (total (tr.size i N) d (m r))) := fun x => by rw [h r hr]; rfl
  simp only [Function.comp_apply, Pi.zero_apply, map_zero, sub_zero, e1]
  exact smear_seam R i N (s r).1 (hp r hr) d (m r) e2 (hf r hr) (hg r hr) U

theorem wrapVec_eq (D : Notes tr) {i N k : ℕ} (hk : D.a₀ = k * tr.a N) (q m : Fin 4 → ℤ) :
    wrapVec D i q m = latticeVec tr N (total (tr.size i N) (fun μ => k * q (μ + 1)) fun μ => m (μ + 1)) := by
  ext μ
  change D.a₀ * q μ + tr.side i * m μ = tr.a N * ((k * q (μ - 1 + 1) + tr.size i N * m (μ - 1 + 1) : ℤ) : ℝ)
  rw [hk, sub_add_cancel, ← tr.lattice_side i N]; push_cast; ring

theorem seamSign_rot (p : ZMod 2) (m : Fin 4 → ℤ) : seamSign p (fun μ => m (μ + 1)) = seamSign p m := by
  have : ∑ μ, m (μ + 1) = ∑ μ, m μ := Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) m
  unfold seamSign; rw [this]

/-- **The leaf `SeamTranslation D.raw`**, from the clause `Grid`. -/
theorem seamTranslation_raw (D : Notes tr) (hG : Grid D) : SeamTranslation D.raw := by
  refine Eventually.of_forall fun i 𝓥 S par δ q h𝓥 hδ => ?_
  filter_upwards [hG.sites] with N ⟨k, hk⟩ w hw h1 h2
  have e : ∀ m, wrapVec D.raw i q m = latticeVec tr N (total (tr.size i N) (fun μ => k * q (μ + 1)) fun μ => m (μ + 1)) :=
    wrapVec_eq D hk q
  have key := wordVal_seam D.R i N (fun μ => k * q (μ + 1)) w Prod.fst (wrap D.raw i q) (fun s => par s.1.1) (fun s μ => s.2 (μ + 1))
    (fun r hr γ => (h𝓥 _ (hw r hr).1).2.1 i N γ) (fun r _ => by unfold wrap; rw [e]; rfl)
    (fun r hr => inBox_of_inside hδ h1 (List.mem_map_of_mem hr)) (fun r hr => inBox_of_inside hδ h2 (List.mem_map_of_mem hr))
  simp only [seamSign_rot] at key
  exact key

end LatticeMove
