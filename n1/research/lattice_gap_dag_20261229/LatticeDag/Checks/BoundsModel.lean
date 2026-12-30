import LatticeDag.Bounds
import XuGap.ActualU2OriginalDenominator

/-!
# The six leaves of `Bounds.lean` can hold together

A small model: the couplings and lattices are those of a real trajectory, the vacuum integral is the actual one, the
renormalization is zero and the scalar of each label is `-∫ f`. Then each field is the number `∫ f`. So all quantifiers of
the leaves are checked together, for every label, also the label 0. The model says nothing about the physical fields.
It also shows why the scalar `u` of the two steps `VacuumLower` and `FilledNumerator` is not in a leaf: it may be `log |Z|`, and
then the first step is empty.
-/

open Filter Topology GoT LatticeGap Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.Compact
noncomputable section
namespace LatticeDag.BoundsSplit.Model

theorem log_run : Tendsto (fun N : ℕ => (3 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1)) / Real.log (1 / (1 / ((N : ℝ) + 1))))
    atTop (𝓝 (3 / Real.pi ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : Real.log ((N : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [one_div_one_div, mul_div_assoc, div_self h, mul_one]

/-- Spacing `1/(N+1)`, period `4 (i+1)!`, the coupling with the one-loop slope, mass 0. -/
def tr : Trajectory where
  a N := 1 / ((N : ℝ) + 1)
  a_pos N := by positivity
  a_lim := tendsto_one_div_add_atTop_nhds_zero_nat
  side i := 4 * ((i + 1).factorial : ℝ)
  side_lim := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
    have : ((i + 1 : ℕ) : ℝ) ≤ (i + 1).factorial := by exact_mod_cast Nat.self_le_factorial _
    push_cast at this; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  lattice i N := ⟨4 * (i + 1).factorial * (N + 1), by
    have := Nat.mul_pos (Nat.factorial_pos (i + 1)) N.succ_pos
    rw [mul_assoc]; simp only [Nat.succ_eq_add_one] at this; omega, by
    rw [mul_assoc]; exact (by decide : Even 4).mul_right _⟩
  lattice_side i N := by push_cast; field_simp
  β _ N := 3 / Real.pi ^ 2 * Real.log ((N : ℝ) + 1)
  β_nonneg _ N := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]))
  β_run _ := log_run
  m _ _ := 0
  m_nonneg _ _ := le_rfl
  m_lim _ K := by simp

def zeroR (t : Trajectory) : Renormalization t where
  ren _ _ := 0
  ren_dim _ _ _ _ _ _ := by simp
  ren_bound _ _ _ _ _ ε _ := ⟨0, fun _ _ => by simp [coeff]⟩

def zz (_ _ : ℕ) (_ : Label) (f : Test) : ℂ := -∫ x, f x

/-- The value of a word. -/
def val (w : Word) : ℂ := (w.map fun p => ∫ x, p.2 x).prod

theorem obs (t : Trajectory) (i N : ℕ) (w : Word) (U) : wordObs (zeroR t) zz i N w U = algebraMap ℂ _ (val w) := by
  rw [wordObs, val, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [Renormalization.smear, zeroR, zz]

theorem int_eq (t : Trajectory) (i N : ℕ) (w : Word) : wordInt (zeroR t) zz i N w = val w * vac t i N := by
  unfold wordInt vac denominator
  rw [← integral_const_mul]
  congr 1; funext U
  rw [obs, Algebra.algebraMap_eq_smul_one, map_smul, berezin_one, smul_eq_mul]
  ring

theorem vac_ne (t : Trajectory) (hm : ∀ i N, t.m i N = 0) (i N : ℕ) : vac t i N ≠ 0 := by
  have h := XuGap.ActualU2EndpointBridge.original_massless_denominator_positive_of_flat_overlap_unit (t.lattice i N) (t.β i N)
    (XuGap.ActualU2FlatInvertibility.flat_overlap_unit (t.lattice i N) (t.β i N))
  intro h0
  unfold vac at h0
  rw [hm] at h0
  rw [show denominator (n := (t.lattice i N).n) (t.β i N) 0 = 0 from h0] at h
  simp at h

theorem val_eq (t : Trajectory) (hm : ∀ i N, t.m i N = 0) (i N : ℕ) (w : Word) : wordVal (zeroR t) zz i N w = val w := by
  have : wordVal (zeroR t) zz i N w = wordInt (zeroR t) zz i N w / vac t i N := rfl
  rw [this, int_eq, mul_div_cancel_right₀ _ (vac_ne t hm i N)]

def D : Notes tr where
  R := zeroR _
  z := zz
  G := Set.univ
  θ _ V := V
  a₀ := 1

theorem int_shift (v : E4) (f : Test) : ∫ x, shiftT v f x = ∫ x, f x := integral_sub_right_eq_self (fun x => f x) v

theorem int_refl (μ : Fin 4) (f : Test) : ∫ x, reflT μ f x = star (∫ x, f x) := by
  have h1 : ∫ x, reflT μ f x = ∫ x, star (f x) :=
    (flip μ).measurePreserving.integral_comp (flip μ).toHomeomorph.measurableEmbedding fun x => star (f x)
  rw [h1]; exact integral_conj

theorem val_shift (v : E4) (w : Word) : val (w.map (shiftM v)) = val w := by
  rw [val, val, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => int_shift v p.2

theorem val_append (w w' : Word) : val (w ++ w') = val w * val w' := by simp [val]

theorem val_refl (θ) (μ : Fin 4) (w : Word) : val (reflW θ μ w) = star (val w) := by
  rw [val, reflW, List.map_reverse, List.prod_reverse, List.map_map, val]
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, star_mul', Function.comp_apply] at ih ⊢
    rw [ih, ← int_refl μ p.2]; rfl

theorem conventions : Conventions D where
  span := by show Submodule.span ℂ Set.univ = ⊤; exact Submodule.span_univ
  theta_theta _ _ _ := rfl
  orbit V _ := ⟨{V}, by simp, fun _ _ => Set.mem_univ _, fun _ _ h => h⟩
  parity V _ := ⟨0, fun i N γ => by
    show (0 : Raw) ∈ _
    exact zero_mem _, fun h => absurd rfl h⟩
  linear _ _ _ := ⟨fun f g => by
      show -∫ x, (f x + g x) = -(∫ x, f x) + -∫ x, g x
      rw [integral_add f.integrable g.integrable, neg_add], fun c f => by
      show -∫ x, c * f x = c * -∫ x, f x
      rw [integral_const_mul, mul_neg]⟩

theorem grid_ok : Grid D where
  pos := one_pos
  sites := Eventually.of_forall fun N => ⟨N + 1, by
    show (1 : ℝ) = ((N + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)); push_cast; field_simp⟩
  cells x := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max x 0)
    have h0 : 0 < m := by exact_mod_cast (le_max_right _ _).trans_lt hm
    refine ⟨m, by show x < m * (1 : ℝ); rw [mul_one]; exact (le_max_left _ _).trans_lt hm, ?_⟩
    filter_upwards [eventually_ge_atTop m] with i hi
    obtain ⟨H, hH⟩ := Nat.dvd_factorial h0 (hi.trans i.le_succ)
    refine ⟨H, ?_⟩
    show 4 * ((i + 1).factorial : ℝ) = 2 * H * (2 * m * 1)
    have : ((i + 1).factorial : ℝ) = m * H := by exact_mod_cast hH
    rw [this]; ring

theorem translation : GridTranslation D :=
  Eventually.of_forall fun i 𝓥 δ q _ _ => Eventually.of_forall fun N w _ _ _ => by
    show wordVal (zeroR _) zz i N _ = wordVal (zeroR _) zz i N w
    rw [val_eq _ (fun _ _ => rfl), val_eq _ (fun _ _ => rfl), val_shift]

theorem reflection : ReflectionPositive D := by
  refine Eventually.of_forall fun i μ δ _ n w _ c η hη => Eventually.of_forall fun N => ?_
  refine ⟨‖∑ s, c s * val (w s)‖ ^ 2, by positivity, ?_⟩
  have : ∑ s, ∑ s', star (c s) * c s' * wordVal D.R D.z i N (reflW D.θ μ (w s) ++ w s') =
      ((‖∑ s, c s * val (w s)‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ s s', wordVal D.R D.z i N (reflW D.θ μ (w s) ++ w s') = star (val (w s)) * val (w s') := fun s s' => by
      show wordVal (zeroR _) zz i N _ = _
      rw [val_eq _ (fun _ _ => rfl), val_append, val_refl]
    simp only [e]
    push_cast
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    simp only [map_mul, Complex.star_def]; ring
  rw [this, sub_self, norm_zero]; exact hη.le

/-- The logarithm of the partition function. -/
def logZ (t : Trajectory) (i N : ℕ) : ℝ := Real.log ‖vac (massless t) i N‖

/-- **The first step has no content while `u` is free.** -/
theorem vacuumLower_free (t : Trajectory) : VacuumLower (tr := t) (logZ t) :=
  ⟨0, Eventually.of_forall fun i => Eventually.of_forall fun N => by
    show Real.exp (Real.log _ - _) ≤ _
    rw [zero_mul, sub_zero, Real.exp_log (norm_pos_iff.2 (vac_ne _ (fun _ _ => rfl) i N))]⟩

theorem cell_compact (ℓ δ : ℝ) (n) : IsCompact (cell ℓ δ n) := by
  have : cell ℓ δ n = (EuclideanSpace.equiv (Fin 4) ℝ) ⁻¹'
      Set.Icc (fun μ => ℓ * n μ + δ) (fun μ => ℓ * (n μ + 1) - δ) := by
    ext x
    simp only [cell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, ← forall_and]
    rfl
  rw [this]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc

/-- One field in one cell. The bound does not depend on the cell. -/
theorem int_cell (ℓ δ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : Fin 4 → ℤ) (f : Test), tsupport f ⊆ cell ℓ δ n →
    SchwartzMap.seminorm ℂ 0 0 f ≤ 1 → ‖∫ x, f x‖ ≤ C := by
  refine ⟨max 1 (volume.real (cell ℓ δ 0)), le_max_left _ _, fun n f hf h1 => ?_⟩
  set v : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => -(ℓ * n μ)
  have hs : tsupport (shiftT v f) ⊆ cell ℓ δ 0 := fun x hx μ => by
    have h := hf (shiftT_supp hx) μ
    have e : (x - v) μ = x μ + ℓ * n μ := by show x μ - -(ℓ * n μ) = _; ring
    rw [e] at h
    simp only [Pi.zero_apply, Int.cast_zero]
    constructor <;> nlinarith [h.1, h.2]
  rw [← int_shift v f]
  have hz : ∀ x ∉ cell ℓ δ 0, shiftT v f x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport fun h => hx (hs h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) (cell_compact ℓ δ 0).measure_lt_top fun x _ => ?_).trans ?_
  · exact (SchwartzMap.norm_le_seminorm ℂ (shiftT v f) x).trans ((shiftT_norm v f 0).trans h1)
  · rw [one_mul]; exact le_max_right _ _

theorem card_grid (H : ℕ) : (grid H).card = (2 * H) ^ 4 := by
  have : (2 * (H : ℤ)).toNat = 2 * H := by omega
  simp [grid, box, this]

theorem prod_le {C : ℝ} (hC : 0 ≤ C) : ∀ w : Word, (∀ p ∈ w, ‖∫ x, p.2 x‖ ≤ C) → ‖val w‖ ≤ C ^ w.length
  | [], _ => by simp [val]
  | p :: w, h => by
    have h1 := prod_le hC w fun q hq => h q (by simp [hq])
    have : val (p :: w) = (∫ x, p.2 x) * val w := by simp [val]
    rw [this, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h p (by simp)) h1 (norm_nonneg _) hC

theorem filled_ok : FilledNumerator D (logZ tr) := by
  intro 𝓥 k m δ _ _ _
  obtain ⟨C, hC, hb⟩ := int_cell (2 * m * D.a₀) δ
  refine ⟨C ^ k, 0, Eventually.of_forall fun i H _ => Eventually.of_forall fun N w ⟨c, hc, hw⟩ => ?_⟩
  have hv : ‖val w‖ ≤ (C ^ k) ^ (2 * H) ^ 4 := by
    refine (prod_le (zero_le_one.trans hC) w fun p hp => ?_).trans ?_
    · have : p ∈ (w : Multiset Mark) := hp
      rw [hw, Finset.mem_sum] at this
      obtain ⟨n, hn, hp⟩ := this
      exact hb n p.2 ((hc n hn).supp p hp) ((hc n hn).norm p hp 0 le_rfl)
    · rw [← pow_mul]
      refine pow_le_pow_right₀ hC ?_
      have : w.length = ∑ n ∈ grid H, (c n).length := by
        have := congrArg Multiset.card hw
        simpa using this
      rw [this, ← card_grid, mul_comm]
      exact (Finset.sum_le_card_nsmul _ _ k fun n hn => (hc n hn).len).trans (by simp)
  show ‖wordInt (zeroR _) zz i N w‖ ≤ Real.exp (Real.log _) * _
  rw [int_eq, norm_mul, Real.exp_log (norm_pos_iff.2 (vac_ne _ (fun _ _ => rfl) i N)), mul_comm]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

/-- **All six leaves hold in the model.** -/
theorem leaves : Leaves (zeroR tr) zz D where
  grid := grid_ok
  conventions := conventions
  translation := translation
  reflection := reflection
  filled := filledCells (vacuumLower_free tr) filled_ok
  mass := fun _ _ _ _ _ _ => ⟨0, Eventually.of_forall fun i η hη => Eventually.of_forall fun N w _ => by
    show ‖_ - wordVal (zeroR _) zz i N w‖ ≤ η
    rw [val_eq _ (fun _ _ => rfl), val_eq _ (fun _ _ => rfl), sub_self, norm_zero]; exact hη.le⟩

/-- The two steps for some `u` say the same as the leaf `FilledCells`. -/
theorem filled_iff {t : Trajectory} (D : Notes t) :
    (∃ u, VacuumLower (tr := t) u ∧ FilledNumerator D u) ↔ FilledCells D := by
  constructor
  · rintro ⟨u, h5, h6⟩; exact filledCells h5 h6
  · intro h
    refine ⟨_, vacuumLower_free t, fun 𝓥 k m δ h1 h2 h3 => ?_⟩
    obtain ⟨K, r, -, h⟩ := h 𝓥 k m δ h1 h2 h3
    refine ⟨K, r, h.mono fun i hi H hH => (hi H hH).mono fun N hN w hw => ?_⟩
    have hz := vac_ne (massless t) (fun _ _ => rfl) i N
    have e : wordInt D.R D.z i N w = vac (massless t) i N * wordVal D.R D.z i N w := by
      show _ = vac (massless t) i N * (wordInt D.R D.z i N w / vac (massless t) i N)
      rw [mul_div_cancel₀ _ hz]
    show ‖wordInt D.R D.z i N w‖ ≤ Real.exp (Real.log _) * _
    rw [e, norm_mul, Real.exp_log (norm_pos_iff.2 hz)]
    exact mul_le_mul_of_nonneg_left (hN w hw) (norm_nonneg _)

end LatticeDag.BoundsSplit.Model

